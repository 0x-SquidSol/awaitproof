// Asks what has to hold and what the calls do, and writes the answers down in `awaitproof.json`. It only reads the code to know what to ask:
// whether the settings fit the code is for the translator to say.
import fs from 'node:fs';
import path from 'node:path';
import { createInterface } from 'node:readline';
import ts from 'typescript';
import { FILE, NotReady, type Proof, read } from './check.ts';
import { unfit } from './classes.ts';
import { CLAIMS, once, readTsconfig } from './overlapping.ts';
import { functionIn, routesIn } from './routes.ts';
import { ROLES } from './words.ts';

type Found = { file: string; name: string; fn: ts.FunctionDeclaration | ts.ArrowFunction | ts.FunctionExpression | ts.MethodDeclaration; plain: boolean; route?: boolean; around?: Found['fn'][]; of?: ts.ClassDeclaration }; // `plain`: it handles a request itself. `of`: it is a method of this class
type Called = { path: string; call: ts.CallExpression };
const SHAPE = `awaitproof looks for functions that handle one request, with something that stands at the top of a file or is imported:

    import { bank, refunds } from './services.js';

    export async function refund(order: string) {
      if (!(await refunds.claim(order))) return 'already paid back';
      await bank.refund(order);
      return 'paid back';
    }

It can also be a route of a web server, or a function that is given to a framework:

    app.post('/refund', async (req, res) => { … });
    export const refund = onRequest(async (req, res) => { … });

Or a function that is given what it uses, and gives back the one that handles a request:

    export function makeRefunds({ refunds, bank }: { refunds: Refunds; bank: Bank }) {
      return async (order: string) => { … };
    }

Or a method of a class, which has what it uses:

    export class Shop {
      constructor(private readonly refunds: Refunds, private readonly bank: Bank) {}
      async refund(order: string) { … }
    }

The first and the third can also be arrow functions in a \`const\`, such as \`export const refund = async (order: string) => { … }\`.`;

/** Questions on the terminal. The answers can also come from a file or another program. */
function terminal(say: (text: string) => void) {
  const lines = createInterface({ input: process.stdin }), next = lines[Symbol.asyncIterator]();
  const ask = async (question: string): Promise<string> => { process.stdout.write(question); const l = await next.next(); if (l.done) throw new NotReady('\nThe answers ended here, so nothing was written.'); if (!process.stdin.isTTY) say(l.value); return l.value.trim(); };
  const pick = async <T>(question: string, options: readonly (readonly [text: string, value: T])[]): Promise<T> => {
    say(`\n${question}`); options.forEach(([text], i) => say(`  ${i + 1}. ${text}`));
    for (;;) { const a = await ask('> '), o = /^\d+$/.test(a) ? options[Number(a) - 1] : undefined; if (o) return o[1]; say(`A number from 1 to ${options.length}, please.`); }
  };
  return { ask, pick, close: () => lines.close() };
}

const bare = (e: ts.Expression): ts.Expression => (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e) || ts.isAsExpression(e) || ts.isSatisfiesExpression(e) ? bare(e.expression) : e);
const upTo = (n: ts.Node): ts.Node => (ts.isVariableDeclaration(n) ? n : upTo(n.parent)); // the variable that an arrow function stands in
const short = (n: ts.Node) => { const t = n.getText().replace(/\s+/g, ' '); return t.length > 90 ? `${t.slice(0, 87)}...` : t; };

/** Asks for one more proof, and says what it is called. */
export async function init(project: string, only: string | undefined, say: (text: string) => void): Promise<string> {
  const config = path.join(project, 'tsconfig.json'); if (!fs.existsSync(config)) throw new NotReady('There is no tsconfig.json here. Run this in the folder of a TypeScript project.');
  const had = fs.existsSync(path.join(project, FILE)) ? read(project) : new Map<string, Proof>();
  const { tsconfig: settings, wrong } = readTsconfig(project); if (wrong) throw new NotReady(wrong); const chosen = only && path.resolve(project, only).replace(/\\/g, '/');
  if (chosen && !fs.existsSync(chosen)) throw new NotReady(`There is no file ${only}.`);
  const program = ts.createProgram(chosen ? [...new Set([...settings.fileNames, chosen])] : settings.fileNames, settings.options), checker = program.getTypeChecker();
  const files = program.getSourceFiles().filter((f) => !f.isDeclarationFile && !program.isSourceFileFromExternalLibrary(f) && (!chosen || path.resolve(f.fileName) === path.resolve(chosen)));
  // Every function at the top of a file, also an arrow function in a `const`.
  const functions = (s: ts.Statement): Pick<Found, 'name' | 'fn'>[] => {
    if (ts.isFunctionDeclaration(s)) return s.name && s.body ? [{ name: s.name.text, fn: s }] : []; if (!ts.isVariableStatement(s) || !(s.declarationList.flags & ts.NodeFlags.Const)) return [];
    return s.declarationList.declarations.flatMap((d) => { const f = d.initializer && bare(d.initializer); return ts.isIdentifier(d.name) && f && ts.isArrowFunction(f) ? [{ name: d.name.text, fn: f }] : []; });
  };
  // `const refund = onRequest(async (…) => …)`: it is given to a framework, which calls it.
  const given = (s: ts.Statement): Pick<Found, 'name' | 'fn'>[] => {
    if (!ts.isVariableStatement(s) || !(s.declarationList.flags & ts.NodeFlags.Const)) return [];
    return s.declarationList.declarations.flatMap((d) => { const i = d.initializer && bare(d.initializer), f = i && ts.isCallExpression(i) ? functionIn(i) : undefined; return ts.isIdentifier(d.name) && f && !isMaker(f) ? [{ name: d.name.text, fn: f }] : []; });
  };
  const givesBack = ({ body }: Found['fn']) => (ts.isBlock(body!) ? body.statements.find(ts.isReturnStatement)?.expression : body);
  const routes = new Map(files.map((f) => [f, routesIn(f)] as const)), named = new Set([...routes.values()].flat().flatMap((r) => { const s = !r.fn && checker.getSymbolAtLocation(bare(r.handler)); return s ? [s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s] : []; }));
  const isMaker = (fn: Found['fn']) => { const r = givesBack(fn); return !!r && ts.isArrowFunction(bare(r)); };
  // What a class has: `has` says what `this.refunds` is, and a method or an arrow function in there is one that the translator reads too.
  const has = (c: ts.ClassDeclaration, name: string) => [...c.members.filter((m) => m.name), ...c.members.filter(ts.isConstructorDeclaration).flatMap((m) => m.parameters.filter((p) => ts.isParameterPropertyDeclaration(p, m)))].find((m) => m.name!.getText() === name);
  const methodIn = (m: ts.Node | undefined): Found['fn'] | undefined => { if (m && ts.isMethodDeclaration(m)) return m.body && m; const f = m && ts.isPropertyDeclaration(m) && m.initializer && bare(m.initializer); return f && ts.isArrowFunction(f) ? f : undefined; };
  const methods = (c: ts.ClassDeclaration) => c.members.flatMap((m) => { const fn = methodIn(m); return fn && c.name && !ts.isPrivateIdentifier(m.name!) && !(ts.getCombinedModifierFlags(m) & (ts.ModifierFlags.Private | ts.ModifierFlags.Protected | ts.ModifierFlags.Static)) ? [{ name: `${c.name.text}.${m.name!.getText()}`, fn, of: c }] : []; });
  const pathOf = (e: ts.Expression): string | undefined => { const x = bare(e); if (ts.isIdentifier(x)) return x.text; if (x.kind === ts.SyntaxKind.ThisKeyword) return 'this'; const on = ts.isPropertyAccessExpression(x) && pathOf(x.expression); return on ? `${on}.${(x as ts.PropertyAccessExpression).name.text}` : undefined; };
  const target = (s: ts.Symbol) => (s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s), exported = (f: ts.SourceFile): Set<ts.Symbol> => { const m = checker.getSymbolAtLocation(f); return new Set(m ? checker.getExportsOfModule(m).map(target) : []); };
  /** The calls in a function that go to something from outside of it, each path once. */
  const callsOf = ({ fn, plain, around = [], of }: Pick<Found, 'fn' | 'plain' | 'around' | 'of'>): Called[] => {
    const calls: Called[] = [], own = fn.getSourceFile(), out = exported(own), helpers = new Map<ts.Node, ts.FunctionDeclaration | ts.ArrowFunction>(), looked = new Set<ts.Node>([fn]);
    // Something that the function is given, or that is made once: in it, at the top of a file, or in another file. Not what JavaScript comes with, nor a function of its own.
    const isOutside = (e: ts.Expression, whole: boolean): boolean => {
      const x = bare(e); if (ts.isPropertyAccessExpression(x)) { if (x.expression.kind !== ts.SyntaxKind.ThisKeyword) return isOutside(x.expression, false); const m = of && has(of, x.name.text); return !!m && !methodIn(m) && !ts.isMethodDeclaration(m); } if (!ts.isIdentifier(x)) return false;
      const s = checker.getSymbolAtLocation(x), first = s && target(s); let d: ts.Node | undefined = first?.declarations?.[0]; if (!d || program.isSourceFileDefaultLibrary(d.getSourceFile())) return false;
      if (plain && s !== first) return true; // imported
      const made = ts.isVariableDeclaration(d) && d.initializer ? bare(d.initializer) : d; while (ts.isBindingElement(d) || ts.isBindingName(d)) d = d.parent;
      if (around.some((f) => (ts.isParameter(d!) ? d.parent === f : ts.isVariableDeclaration(d!) && d.parent.parent.parent === f.body && !whole && !helpers.has(made)))) return true; // the function around a route is given it, or makes it
      if (plain) return d.getSourceFile() === own && (helpers.has(made) ? whole && made !== fn && out.has(first!) : ts.isVariableDeclaration(d) ? ts.isSourceFile(d.parent.parent.parent) : ts.isClassDeclaration(d) && !whole);
      if (ts.isParameter(d)) return d.parent === fn;
      return !whole && ts.isVariableDeclaration(d) && (ts.isSourceFile(d.parent.parent.parent) || d.parent.parent.parent === fn.body);
    };
    const note = (n: ts.Node): void => { if (ts.isFunctionDeclaration(n) && n.body) helpers.set(n, n); if (ts.isVariableDeclaration(n) && n.initializer && n.parent.flags & ts.NodeFlags.Const) { const f = bare(n.initializer); if (ts.isArrowFunction(f)) helpers.set(f, f); } ts.forEachChild(n, note); }; note(own);
    const look = (n: ts.Node): void => {
      if (ts.isCallExpression(n)) {
        if (isOutside(n.expression, true)) { const p = pathOf(n.expression); if (p && !calls.some((c) => c.path === p)) calls.push({ path: p, call: n }); }
        else if (plain) { // a function next to it, which the translator reads too
          const x = bare(n.expression), m = of && ts.isPropertyAccessExpression(x) && x.expression.kind === ts.SyntaxKind.ThisKeyword ? methodIn(has(of, x.name.text)) : undefined; if (m && !looked.has(m)) { looked.add(m); look(m.body!); }
          const d = ts.isIdentifier(x) ? checker.getSymbolAtLocation(x)?.valueDeclaration : undefined, f = d && helpers.get(ts.isVariableDeclaration(d) && d.initializer ? bare(d.initializer) : d);
          if (f && !looked.has(f)) { looked.add(f); look(f.body!); }
        }
      }
      ts.forEachChild(n, look);
    };
    look(fn.body!); if (!around.length && !of) return calls;
    // What the other routes there, or the other methods, call on the same stores counts too.
    const on = (p: string) => p.slice(0, p.lastIndexOf('.')), stores = new Set(calls.filter((c) => c.path.includes('.')).map((c) => on(c.path))), first = calls.length; look(of ?? around[0].body!); return calls.filter((c, i) => i < first || (c.path.includes('.') && stores.has(on(c.path))));
  };
  // The functions around a route, the one at the top of the file first: `export function routes(app, { db, bank }) { app.post(…) }`.
  const aroundOf = (n: ts.Node): Found['fn'][] => { const all: Found['fn'][] = []; for (let x = n.parent; x && !ts.isSourceFile(x); x = x.parent) if (ts.isFunctionDeclaration(x) || ts.isArrowFunction(x) || ts.isFunctionExpression(x)) all.unshift(x); return all; };
  const nextTo = (e: ts.Expression): Found['fn'] | undefined => { // `app.post('/refund', refund)`, with `const refund = async (req, res) => …` in the same function
    const x = bare(e), d = ts.isIdentifier(x) ? checker.getSymbolAtLocation(x)?.valueDeclaration : undefined, f = d && ts.isVariableDeclaration(d) && d.initializer && d.parent.flags & ts.NodeFlags.Const ? bare(d.initializer) : d;
    return f && aroundOf(f).length && (ts.isFunctionDeclaration(f) || ts.isArrowFunction(f) || ts.isFunctionExpression(f)) && f.body ? f : undefined;
  };
  // Those that give back an arrow function, the routes, and those that others can call and that use something from outside. Not if they only add routes.
  const found: Found[] = files.flatMap((f) => {
    const out = exported(f), file = path.relative(project, f.fileName).replace(/\\/g, '/'), addsRoutes = (fn: ts.Node) => routes.get(f)!.some((r) => r.handler.pos >= fn.pos && r.handler.end <= fn.end), isOpen = (fn: ts.Node) => [...out, ...named].some((s) => s.valueDeclaration === (ts.isFunctionDeclaration(fn) ? fn : upTo(fn)));
    return [...[...f.statements.flatMap(functions), ...f.statements.flatMap(given)].map((x): Found => ({ file, ...x, plain: !isMaker(x.fn) })).filter((x) => !x.plain || (isOpen(x.fn) && !addsRoutes(x.fn) && !!callsOf(x).length)),
      ...f.statements.filter(ts.isClassDeclaration).flatMap(methods).map((x): Found => ({ file, ...x, plain: true })).filter((x) => !!callsOf(x).length),
      ...routes.get(f)!.flatMap((r): Found[] => { const fn = r.fn ?? nextTo(r.handler); return fn ? [{ file, name: r.name, fn, plain: true, route: true, around: aroundOf(r.handler) }] : []; }).filter((x) => !!callsOf(x).length)];
  });
  if (!found.length) throw new NotReady(`There is no function here that awaitproof can look at${only ? `, in ${only}` : ''}.\n\n${SHAPE}\n\nOften it is enough to move the part that matters into a function like that.`);

  const { ask, pick, close } = terminal(say);
  try {
    if (found.length === 1) say(`This is about ${found[0].name} in ${found[0].file}.`);
    const it = found.length === 1 ? found[0] : await pick(`Which function is it about?${found.length > 15 && !only ? ' (To see fewer, name a file: `awaitproof init src/refunds.ts`)' : ''}`, found.map((f) => [`${f.name}  (${f.file})`, f] as const)), { file, name: called, fn, plain, route } = it, sets = plain ? (it.around ?? []) : [fn]; // what is set before there is any request
    if (it.of) { // before any other question: there is a class that can't be checked, whatever is answered
      const no = unfit({ program, project: program.getSourceFiles().filter((f) => !program.isSourceFileDefaultLibrary(f) && !program.isSourceFileFromExternalLibrary(f)), file: it.of.getSourceFile(), root: project, entry: called }); if (no) { const f = no.n.getSourceFile(), { line } = f.getLineAndCharacterOfPosition(no.n.getStart()); throw new NotReady(`\n${called} can't be checked like this. Nothing was written.\n${path.relative(project, f.fileName).replace(/\\/g, '/')}:${line + 1}: ${no.why}`); }
    }
    const claim = await pick('What has to hold, however many requests come in at the same time?', [['Never more than a limit leaves, such as money or messages', 'limit'], ['Nothing is paid, sent or used twice', 'once'], ['No balance goes below zero', 'balance']] as const);
    const each = claim === 'limit' && (await pick('Is it one limit for all together?', [['Yes, one for all together', false], ['No, each person, day or other thing has its own', true]] as const));

    // ---- the calls ----
    const calls = callsOf(it); if (!calls.length) throw new NotReady(`${called} calls nothing that it was given, so there is nothing to prove about it.\n\n${SHAPE}`);

    const kind = (t: ts.Type): string => { const p = (checker as unknown as { getPromisedTypeOfPromise(t: ts.Type): ts.Type | undefined }).getPromisedTypeOfPromise(t); if (p) return kind(p); const is = (f: ts.TypeFlags) => (t.isUnion() ? t.types : [t]).every((x) => !!(x.flags & f)); return t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown) ? '?' : is(ts.TypeFlags.NumberLike) ? 'Rat' : is(ts.TypeFlags.StringLike) ? 'String' : is(ts.TypeFlags.BooleanLike) ? 'Bool' : ''; };
    const effects: Record<string, string> = {}, effectArgs: Record<string, number[]> = {}, others: string[] = []; let limitArg: ts.Expression | undefined;
    const roles = Object.keys(CLAIMS[claim].calls).filter((r) => claim !== 'limit' || r.endsWith('For') === each);
    for (const { path: p, call } of calls) {
      const args = call.arguments.map((a) => kind(checker.getTypeAtLocation(a))), gives = kind(checker.getTypeAtLocation(call)), { line } = call.getSourceFile().getLineAndCharacterOfPosition(call.getStart());
      const fits = roles.filter((r) => { const c = CLAIMS[claim].calls[r]; return (c.gives === 'Unit' || c.gives === gives) && ['String', 'Rat'].every((ty) => args.filter((a) => a === ty || a === '?').length >= c.takes.filter((t) => t === ty).length) && args.length >= c.takes.length; }); // `?`: it can be anything, and the translator asks for a check then
      if (!fits.length) { others.push(p); continue; } // such as `store.log('asked')`: nothing that the claim knows is told and answers that
      const role = await pick(`What does \`${short(call)}\` do? (line ${line + 1})${fits.length < roles.length ? '\n  (What doesn\'t fit, by what it is told or gives back, is left out.)' : ''}`, [...fits.map((r) => [`It ${ROLES[claim][r].does}`, r] as const), ['Something else, that changes nothing here', undefined] as const]);
      if (!role) { others.push(p); continue; }
      const { takes } = CLAIMS[claim].calls[role], free = call.arguments.map((a, i) => ({ a, i })), told: number[] = [];
      for (const [k, ty] of takes.entries()) {
        const can = free.filter(({ i }) => (args[i] === ty || args[i] === '?') && !told.includes(i));
        told.push(can.length === 1 ? can[0].i : await pick(`In \`${short(call)}\`, which one is ${ROLES[claim][role].told[k]}?`, can.map(({ a, i }) => [short(a), i] as const)));
      }
      effects[p] = role; if (told.length !== args.length || told.some((i, k) => i !== k)) effectArgs[p] = told;
      if (role.startsWith('tryAdd')) limitArg ??= call.arguments[told.at(-1)!];
    }
    const goal = { limit: 'send', once: 'pay', balance: 'takeOut' }[claim], isGoal = (r: string) => r === goal || r === `${goal}For` || r === 'tryTakeOut';
    if (!Object.values(effects).some(isGoal)) throw new NotReady(`\nNothing here ${claim === 'balance' ? 'takes away from a balance' : claim === 'once' ? 'is what must not happen twice' : 'is sent out'}, so there is nothing to prove. Nothing was written.`);

    // ---- the limit ----
    let limit: string | number | undefined;
    if (claim === 'limit') {
      const options: [string, string][] = [], number = (n: ts.Node) => kind(checker.getTypeAtLocation(n)) === 'Rat';
      for (const s of fn.getSourceFile().statements) if (ts.isVariableStatement(s) && s.declarationList.flags & ts.NodeFlags.Const) for (const d of s.declarationList.declarations) if (ts.isIdentifier(d.name) && number(d.name)) options.push([`${d.name.text}, which is ${d.initializer ? short(d.initializer) : 'a number'}`, d.name.text]);
      for (const s of fn.getSourceFile().statements) if (ts.isImportDeclaration(s) && s.importClause?.namedBindings && ts.isNamedImports(s.importClause.namedBindings)) for (const x of s.importClause.namedBindings.elements) if (number(x.name)) options.push([`${x.name.text}, from ${short(s.moduleSpecifier)}`, x.name.text]);
      for (const m of it.of ? [...it.of.members.filter(ts.isPropertyDeclaration), ...it.of.members.filter(ts.isConstructorDeclaration).flatMap((c) => c.parameters.filter((p) => ts.isParameterPropertyDeclaration(p, c)))] : []) if (number(m.name) && !(ts.getCombinedModifierFlags(m as ts.Declaration) & ts.ModifierFlags.Static)) options.push([`this.${m.name.getText()}, which the class has`, `this.${m.name.getText()}`]);
      // What a function that handles a request itself is given is new each time, so it can't be the limit.
      const names = (n: ts.BindingName): ts.Identifier[] => (ts.isIdentifier(n) ? [n] : n.elements.flatMap((x) => (ts.isOmittedExpression(x) ? [] : names(x.name)))), given = (name: string) => `${name}, which is set when the program starts`;
      const atStart = sets.flatMap((f) => (ts.isBlock(f.body!) ? [...f.body.statements] : [])).flatMap((x) => (ts.isVariableStatement(x) && x.declarationList.flags & ts.NodeFlags.Const ? [...x.declarationList.declarations] : []));
      for (const n of [...sets.flatMap((f) => [...f.parameters]), ...atStart].flatMap((p) => names(p.name))) if (number(n)) options.push([given(n.text), n.text]);
      for (const p of sets.flatMap((f) => [...f.parameters])) if (ts.isIdentifier(p.name)) for (const x of checker.getTypeAtLocation(p).getProperties()) if (kind(checker.getTypeOfSymbol(x)) === 'Rat') options.push([`${p.name.text}.${x.name}`, `${p.name.text}.${x.name}`]);
      const told = limitArg && pathOf(limitArg); limit = options.find(([, v]) => v === told)?.[1];
      limit ??= await pick<string | undefined>('What is the limit?', [...options, ['A number that I type in', undefined]]);
      if (limit?.includes('.') && !it.of) throw new NotReady(`\n${once(limit)}. Then ask again. Nothing was written.`); if (limit) say(`\nThe limit is \`${limit}\`.`);
      while (limit === undefined) { const a = await ask('\nThe number: '); if (/^\d+(\.\d+)?$/.test(a)) limit = Number(a); else say('Only digits, such as 100 or 2.5, please.'); }
    }

    // ---- what is written ----
    // What else is called on a store that matters has to be named too, so that nothing is overlooked.
    const on = (p: string) => p.slice(0, p.lastIndexOf('.')), from = (p: string): ts.Symbol | undefined => { // the file that a function is imported from
      let d: ts.Node | undefined = p.includes('.') ? undefined : checker.resolveName(p, fn, ts.SymbolFlags.Value | ts.SymbolFlags.Alias, false)?.declarations?.[0]; while (d && !ts.isImportDeclaration(d)) d = d.parent; return d && checker.getSymbolAtLocation(d.moduleSpecifier);
    };
    const harmless = others.filter((p) => Object.keys(effects).some((e) => (p.includes('.') ? on(p) !== 'this' && on(e) === on(p) : plain && !!from(p) && from(p) === from(e))));
    const words = called.replace(/^\w+ /, '').split('/').filter((w) => /^[\w-]+$/.test(w)).join('-'); // of `POST /orders/:id/refund`, `orders-refund`
    const base = route ? words || called.split(' ')[0].toLowerCase() : called.replace(/^.*\./, '').replace(/^(make|create|build)(?=[A-Z])/, '').replace(/^[A-Z]/, (c) => c.toLowerCase()); const same = [...had].find(([, p]) => p?.claim === claim && p.entry?.file === file && (route ? p.entry.route : p.entry.function) === called)?.[0];
    let name = same !== undefined && (await pick(`${FILE} already has this about ${called}, as "${same}".`, [['Put the new answers in its place', true], ['Keep it, and add this one', false]] as const)) ? same : base; for (let i = 2; name !== same && had.has(name); i++) name = `${base}-${i}`;
    const proof: Proof = { claim, ...(limit !== undefined ? { limit } : {}), entry: { file, ...(route ? { route: called } : { function: called }) }, effects, ...(Object.keys(effectArgs).length ? { effectArgs } : {}), ...(harmless.length ? { harmless } : {}) };
    fs.writeFileSync(path.join(project, FILE), `${JSON.stringify({ proofs: Object.fromEntries(had.set(name, proof)) }, null, 2)}\n`);
    say(`\n${FILE} now has the proof "${name}". Next time, \`awaitproof\` checks it without asking.`);
    return name;
  } finally { close(); }
}
