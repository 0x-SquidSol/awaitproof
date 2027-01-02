// Turns the parts of a TypeScript program that touch guarded state into Lean, so that something can be proved about every
// way in which its calls can overlap. `lean/Awaitproof/Core.lean` says what the result means.
//
//   node tool/overlapping.ts settings.json
//
// Code that doesn't touch it becomes "any value, or any error". Code that does, and isn't in the subset, is an error here: never skipped.
import fs from 'node:fs';
import path from 'node:path';
import ts from 'typescript';
import { changed, exportedElse, isWritten, onlyRead, small, topNames, WORDS } from './names.ts';
import { asFunction, classIn, inClass, inFunction, onlyAsks, type Turned } from './classes.ts';
import { hooks, isNamed } from './hooks.ts';
import { leftOut, type Loaded } from './leftout.ts';
import { functionIn, routesIn } from './routes.ts';

export type Config = {
  // Only `entry`, `effects` and either `claim` or `import` have to be there. `settings` below says what stands for the others.
  root: string; files: string[]; wholeProgram: string[]; entry: { file: string; function: string; route?: string }; namespace: string; out: string; import: string;
  claim?: string; // one of the ready-made claims in `lean/Awaitproof/Claims.lean`: limit, once or balance. `effects` then says which of its calls each one is.
  limit?: string | number; // for the claim `limit`: a `const` at the top or at the start of the entry, a parameter of the entry, or a number. Only for `theorem`, below.
  project?: boolean; // `wholeProgram` wasn't given, so the files that tsconfig.json names belong to it too
  byType?: boolean; // the names in `guarded` were made from `effects`, so another thing with that name only counts if it could be the same by its type
  ignoreFiles?: string[]; // files and folders that never run together with the program, such as tests: what they do with a store doesn't count
  harmless?: string[]; // what else can be called on something that holds guarded state, and doesn't change what the claim is about
  options: Record<string, string[]>; // for a page of one's own: `{"o": ["limit"]}` takes it for granted that `o.limit` stays the same. The tool only looks whether this code changes it.
  types: Record<string, string>; effects: Record<string, string>; effectArgs?: Record<string, number[]>; guarded: Record<string, string>;
  owner: string[]; paid: Record<string, { lean: string; made: string }>; runsOnce: Record<string, string>; known: Record<string, { lean: string; type: string; fields: Record<string, string>; args?: number[] }>; quiet: string[];
  // known: calls that the Lean side describes. `args` are the places of the arguments that it is told, counted from 0; without it, none.
  receipt?: { field: string; type: string; optional: string[] }; // what the answer to a paid call says that it used
  sends?: string; // a pattern: the calls that send a paid request
  client?: { name: string; needs: string; otherwise: string }; // how the library that sends them has to be made
  holders?: string[]; // the types that hold guarded state
  reserved?: string[]; // names that the Lean side already uses
};
// The calls that each ready-made claim knows, with what they are told and what they answer.
type Call = { takes: string[]; gives: string };
const call = (takes: string, gives = 'Unit'): Call => ({ takes: takes ? takes.split(' ') : [], gives });
const LIMIT = { count: call('', 'Rat'), add: call('Rat'), tryAdd: call('Rat Rat', 'Bool'), send: call('Rat') };
export const CLAIMS: Record<string, { lean: string; calls: Record<string, Call> }> = {
  limit: { lean: 'Limit', calls: { ...LIMIT, ...Object.fromEntries(Object.entries(LIMIT).map(([name, c]) => [name + 'For', { ...c, takes: ['String', ...c.takes] }])) } },
  once: { lean: 'Once', calls: { has: call('String', 'Bool'), mark: call('String'), take: call('String', 'Bool'), release: call('String'), pay: call('String') } },
  balance: { lean: 'Balance', calls: { balance: call('String', 'Rat'), putIn: call('String Rat'), takeOut: call('String Rat'), tryTakeOut: call('String Rat', 'Bool') } },
};
/** The calls that only look. They change nothing, so it doesn't matter who else makes them, and when. */
const LOOKS = new Set(['count', 'countFor', 'has', 'balance']);
const WORD: Record<string, string> = { Rat: 'a number', String: 'a text', Bool: 'yes or no', Unit: 'nothing' };
export class Refused extends Error {}
class Inexact extends Error {}
class Unsure extends Inexact {} // only because a number in it could be NaN

// ---- what is written out ----
type Term = { s: string; ty: string; vars: string[]; yes?: string[]; no?: string[]; onlyIf?: boolean }; // `yes` and `no`: the numbers that can't be NaN if this is true, or false; `onlyIf`: it has this type only where TypeScript says so
type IR =
  | { k: 'ret'; t: Term } | { k: 'throw'; t: Term } | { k: 'end'; s: string }
  | { k: 'other'; ty: string; throws: boolean; waits: boolean; note: string } // code that isn't looked into
  | { k: 'call'; s: string; ty: string; vars: string[]; join: boolean }
  | { k: 'bind'; x: string; p: IR; rest: IR } | { k: 'let'; x: string; t: Term; rest: IR }
  | { k: 'if'; c: Term; a: IR; b: IR } | { k: 'catch'; p: IR; e: string; h: IR } | { k: 'then'; how: 'seq' | 'orElse' | 'bind'; p: IR; rest: IR }
  | { k: 'fork'; child: IR } | { k: 'loop'; ty: string; p: IR }; // `ty` is what a `return` in the loop gives
type Bind = { x: string; p: IR } | { x: string; t: Term };
type Mode = 'tail' | 'flow' | 'unit';
type Param = { x: string; ty: string; index: number; field?: string; dflt?: string; real?: boolean }; // `real`: it was translated as a number that can't be NaN
type Fn = { name: string; node: ts.FunctionLikeDeclaration; params: Param[]; ret: string; async: boolean; nan: boolean };

/** JSON in which nothing is there that isn't written there: `effects.toString` is undefined. */
export const parse = (text: string): unknown => JSON.parse(text, (_, v) => (v && typeof v === 'object' && !Array.isArray(v) ? Object.assign(Object.create(null), v) : v));
/** What to do about `o.limit`: whoever made the object `o` can still change it. */
export const once = (p: string) => { const name = p.split('.').at(-1); return `\`${p}\` could change while the program runs, so take it once: \`const ${name} = ${p}\` at the start of the function, or \`{ ${name} }\` in its parameters`; };
/** The settings as somebody writes them: the entry has a function or a route. */
export type Given = Partial<Omit<Config, 'entry'>> & { entry?: { file: string; function?: string; route?: string } };
// The settings, with what stands for those that were left out.
function settings(configPath: string, given?: Given, method = false): Config { // `method`: it can name things of a class, such as `this.db`
  const none = () => Object.create(null), c = given ?? parse(fs.readFileSync(configPath, 'utf8')) as Given, bad = (what: string): never => { throw new Refused(`${path.basename(configPath)}: ${what}`); };
  const e = c.entry; if (!e?.file || !(e.function || e.route)) return bad('"entry" has to say the file and the function, such as {"file": "src/faucet.ts", "function": "makeFaucet"}, or the route, such as {"file": "src/app.ts", "route": "POST /refund"}');
  if (e.function && e.route) return bad('"entry" has a function and a route, and it can only be one of them'); if (e.route && !c.claim) return bad('"route" is only for a ready-made claim');
  if (!c.effects || !Object.keys(c.effects).length) return bad('"effects" has to say which calls matter, such as {"o.store.add": "add"}');
  if (c.claim !== undefined && !Object.hasOwn(CLAIMS, c.claim)) return bad(`there is no claim "${c.claim}", only ${Object.keys(CLAIMS).join(', ')}`);
  for (const h of c.harmless ?? []) if (h in c.effects) return bad(`"${h}" is in "effects" and in "harmless", and it can only be one of them`);
  if (c.claim === undefined && !c.import) return bad('"claim" or "import" has to be there');
  const known = c.claim ? CLAIMS[c.claim].calls : undefined;
  if (known) for (const [p, name] of Object.entries(c.effects)) if (!Object.hasOwn(known, name)) return bad(`"${p}" can't be "${name}": the claim "${c.claim}" knows ${Object.keys(known).join(', ')}`);
  if (c.claim && c.options) return bad('"options" is only for a page of your own. With a ready-made claim, take the value once, as in `const limit = o.limit` at the start of the function, and it is followed');
  if (typeof c.limit === 'string' && /^[\w$]+(\.[\w$]+)+$/.test(c.limit) && !(method && /^this\.[\w$]+$/.test(c.limit))) return bad(`"limit": ${once(c.limit)}, and write "limit": "${c.limit.split('.').at(-1)}"`);
  if (c.limit !== undefined && !(typeof c.limit === 'number' ? /^\d+(\.\d+)?$/ : method ? /^(this\.#?)?[\w$]+$/ : /^[\w$]+$/).test(String(c.limit))) return bad('"limit" has to be a number, or the name of a constant or a parameter, such as "LIMIT"');
  const first = e.file.split('/');
  return {
    root: '.', files: [e.file], wholeProgram: [first.length > 1 ? first[0] : '.'], namespace: 'Code', out: 'Code.lean', import: 'Awaitproof.ProveClaim', types: none(), options: none(), owner: [], paid: none(), runsOnce: none(), known: none(), quiet: [],
    guarded: Object.assign(none(), Object.fromEntries(Object.keys(c.effects).map((p) => p.split('.')).filter((p) => p.length > 1).map((p) => [p[p.length - 2], e.file]))), ...c, entry: { ...e, function: e.function || e.route! }, byType: !c.guarded, project: !c.wholeProgram,
  } as Config;
}

const libraries = new Map<string, ts.SourceFile | undefined>();
type Translated = { lean: string; report: string[]; theorem?: string; places: { call: string; at: string }[]; inMemory: string[] };
// A method: its class is written down as a function that is given what the constructor is given, and gives back the method. Then that is read.
function ofClass(configPath: string, readSource: (file: string) => string | undefined, config: Config, given: Given | undefined, turn: (config: Config) => Turned): Translated {
  const names = <T>(of: Record<string, T> | undefined) => of && Object.assign(Object.create(null), Object.fromEntries(Object.entries(of).map(([p, v]) => [inFunction(p), v]))) as Record<string, T>, set = given ?? parse(fs.readFileSync(configPath, 'utf8')) as Given;
  if (!config.claim) throw new Refused('a method is only for a ready-made claim'); const turned = turn(config);
  try {
    const t = translate(configPath, (f) => turned.files.get(f) ?? readSource(f), { ...set, entry: { file: config.entry.file, function: config.entry.function.split('.')[0] }, effects: names(config.effects)!, ...(config.effectArgs ? { effectArgs: names(config.effectArgs)! } : {}), ...(config.harmless ? { harmless: config.harmless.map(inFunction) } : {}), ...(typeof config.limit === 'string' ? { limit: inFunction(config.limit) } : {}) }, turned);
    return { ...t, places: t.places.map((x) => ({ ...x, call: inClass(x.call) })), inMemory: t.inMemory.map(inClass) };
  } catch (e) { if (e instanceof Refused) e.message = inClass(e.message); throw e; }
}

/** `tsconfig.json` of this folder, and what is wrong with it if TypeScript can't read it, or a file that it builds on. */
export function readTsconfig(root: string): { tsconfig: ts.ParsedCommandLine; wrong?: string } {
  const { config, error } = ts.readConfigFile(path.join(root, 'tsconfig.json').replace(/\\/g, '/'), ts.sys.readFile), tsconfig = ts.parseJsonConfigFileContent(config ?? {}, ts.sys, root), no = error ?? tsconfig.errors.find((e) => [5083, 6053, 18000].includes(e.code)); // the file isn't there, or it builds on itself
  return { tsconfig, ...(no && { wrong: `tsconfig.json: ${ts.flattenDiagnosticMessageText(no.messageText, ' ')}` }) };
}

/** `given`: the settings, if they don't stand in a file of their own. `theorem`: for a ready-made claim, what has to be proved. `places`: where each call that matters stands. `turned`: for a method, its class as a function. */
export function translate(configPath: string, readSource: (file: string) => string | undefined = () => undefined, given?: Given, turned?: Turned): Translated {
  const config = settings(configPath, given, !turned), theEntry = turned?.called ?? config.entry.function, ready = config.claim ? CLAIMS[config.claim] : undefined, root = path.resolve(path.dirname(configPath), config.root), abs = (f: string) => path.resolve(root, f).replace(/\\/g, '/');
  const { tsconfig, wrong: noConfig } = readTsconfig(root);
  const ignored = (config.ignoreFiles ?? []).map((f) => abs(f).replace(/\/$/, '')), isIgnored = (f: string) => ignored.some((i) => f === i || f.startsWith(`${i}/`));
  const all = config.wholeProgram.flatMap((d) => ts.sys.readDirectory(abs(d), ['.ts', '.tsx', '.mts', '.cts'])).map((f) => f.replace(/\\/g, '/')).filter((f) => !isIgnored(f));
  const host = ts.createCompilerHost(tsconfig.options), real = host.getSourceFile.bind(host);
  const same = JSON.stringify({ ...tsconfig.options, configFilePath: '' }), lib = path.dirname(ts.getDefaultLibFilePath(tsconfig.options)).replace(/\\/g, '/'); // what TypeScript itself brings is read once, also for several proofs
  const readOnce = new Map<string, ts.SourceFile | undefined>(); host.getSourceFile = (f, v, ...r) => {
    if (f.startsWith(`${lib}/`)) { const key = `${same} ${f}`; if (!libraries.has(key)) libraries.set(key, real(f, v, ...r)); return libraries.get(key); }
    if (!readOnce.has(f)) { const text = readSource(path.relative(root, f).replace(/\\/g, '/')); readOnce.set(f, text === undefined ? real(f, v, ...r) : ts.createSourceFile(f, text, v, true)); } return readOnce.get(f);
  };
  const rootFiles = [...new Set([...all, ...(config.project && ready ? tsconfig.fileNames.map((f) => f.replace(/\\/g, '/')) : [])])].filter((f) => !isIgnored(f)), first = ts.createProgram(rootFiles, tsconfig.options, host), known = new Set(first.getSourceFiles().map((f) => abs(f.fileName)));
  const left = config.project && ready ? leftOut({ root, tsconfig, known, sources: first.getSourceFiles(), isIgnored, read: (f) => readSource(path.relative(root, f).replace(/\\/g, '/')) ?? ts.sys.readFile(f) }) : undefined; // files that tsconfig.json leaves out
  const program = left?.using.length ? left.load([...rootFiles, ...left.using], host) : first, checker = program.getTypeChecker(), source = (f: string) => program.getSourceFile(abs(f)) ?? stop(`no such file: ${f}`);
  const report: string[] = [], seen = new Set<ts.Node>(), receipt = config.receipt ?? { field: '', type: '', optional: [] }, holders = new RegExp(`\\b(${(config.holders ?? []).join('|') || '(?!)'})\\b`);
  const sending = (n: ts.Node): boolean => !!config.sends && ts.isCallExpression(n) && new RegExp(config.sends).test(n.expression.getText());

  // For a class: what stands there in the file, and not what was made from it.
  const before = turned ? ts.createSourceFile(turned.file, fs.readFileSync(abs(turned.file), 'utf8'), ts.ScriptTarget.Latest) : undefined, isTurned = (n: ts.Node) => !!turned && n.getSourceFile().fileName === abs(turned.file);
  const textOf = (n: ts.Node): string => { if (!isTurned(n)) return n.getText(); const a = turned!.from(n.getStart()), b = turned!.from(n.end); return before!.text.slice(a, b > a ? b : undefined); };
  function where(n: ts.Node): string { const f = n.getSourceFile(), { line } = isTurned(n) ? before!.getLineAndCharacterOfPosition(turned!.from(n.getStart())) : f.getLineAndCharacterOfPosition(n.getStart()); return `${path.relative(root, f.fileName).replace(/\\/g, '/')}:${line + 1}`; }
  const isLeftOut = (n: ts.Node | undefined): boolean => !!left && !!n && !known.has(abs(n.getSourceFile().fileName));
  const orIgnore = (f: string): string => `If it never runs together with the program, such as a test, say so in the settings: "ignoreFiles": ${JSON.stringify([...(config.ignoreFiles ?? []), path.relative(root, f).replace(/\\/g, '/')])}`;
  function stop(why: string, n?: ts.Node): never { throw new Refused(n ? `${where(n)}: ${why}${isLeftOut(n) && !why.includes('"ignoreFiles"') ? `. tsconfig.json leaves this file out. ${orIgnore(n.getSourceFile().fileName)}` : ''}\n    ${textOf(n).split('\n')[0].slice(0, 140)}` : why); }

  if (noConfig) stop(noConfig);
  if (!(tsconfig.options.strictNullChecks ?? tsconfig.options.strict)) stop('tsconfig.json needs "strict" or "strictNullChecks": without it the types don\'t say what can be missing');

  const settled = (t: ts.Type) => (checker as unknown as { getPromisedTypeOfPromise(t: ts.Type): ts.Type | undefined }).getPromisedTypeOfPromise(t); // TypeScript has it, and doesn't say so
  // ---- finding names ----
  const strip = (e: ts.Node): ts.Node => (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e) || ts.isAsExpression(e) || ts.isSatisfiesExpression(e) || ts.isTypeAssertionExpression(e) ? strip(e.expression) : e);
  const symbolOf = (n: ts.Node): ts.Symbol | undefined => {
    let s = ts.isIdentifier(n) && n.parent && ts.isShorthandPropertyAssignment(n.parent) ? checker.getShorthandAssignmentValueSymbol(n.parent) : checker.getSymbolAtLocation(n);
    if (s && s.flags & ts.SymbolFlags.Alias) s = checker.getAliasedSymbol(s);
    return s;
  };
  const entryFile = source(config.entry.file), returnOf = (b: ts.ConciseBody) => (ts.isBlock(b) ? b.statements.find(ts.isReturnStatement)?.expression : b);
  // The entry: `function make(…) { … }`, or an arrow function in a `const`, as in `const make = (…) => …`. In `const refund = onRequest(async (…) => …)`
  // it is the function that is given there, like the one of a route below. But of `wrap((…) => async (…) => …)`, nobody knows what is given to it.
  const project = program.getSourceFiles().filter((f) => !program.isSourceFileDefaultLibrary(f) && !program.isSourceFileFromExternalLibrary(f) && !isLeftOut(f)); // what is a part of this project
  const others = program.getSourceFiles().filter((f) => isLeftOut(f) && !program.isSourceFileFromExternalLibrary(f) && !program.isSourceFileDefaultLibrary(f)), everyFile = [...project, ...others]; // and what only uses it
  if (!turned && !config.entry.route && classIn(entryFile, config.entry.function)) return ofClass(configPath, readSource, config, given, (c) => asFunction({ program, project, others, file: entryFile, root, entry: c.entry.function, effects: Object.keys(c.effects), looks: Object.keys(c.effects).filter((e) => LOOKS.has(c.effects[e])), harmless: c.harmless ?? [], isGlobal: (x) => !!left && (left.globals.any || left.globals.names.has(x)), stop }));
  const notThere = (): never => stop(`there is no function ${theEntry} at the top of ${config.entry.file}`);
  const named = (): { fn: ts.FunctionDeclaration | ts.ArrowFunction | ts.FunctionExpression; decl: ts.FunctionDeclaration | ts.VariableDeclaration } => {
    const d = entryFile.statements.flatMap((s): (ts.FunctionDeclaration | ts.VariableDeclaration)[] => (ts.isFunctionDeclaration(s) ? [s] : ts.isVariableStatement(s) ? [...s.declarationList.declarations] : []))
      .find((d) => d.name && ts.isIdentifier(d.name) && d.name.text === config.entry.function && !(ts.isFunctionDeclaration(d) && !d.body)) ?? notThere();
    if (ts.isFunctionDeclaration(d)) return { fn: d, decl: d }; const i = d.initializer && strip(d.initializer); let f = i && ts.isArrowFunction(i) ? i : undefined as ts.ArrowFunction | ts.FunctionExpression | undefined;
    if (ready && i && ts.isCallExpression(i)) { const g = functionIn(i), r = g && returnOf(g.body); if (!r || !ts.isArrowFunction(strip(r))) f = g; }
    if (!f) return stop(`${theEntry} has to be a function: \`function ${theEntry}(…) { … }\` or \`const ${theEntry} = (…) => …\``, d);
    return d.parent.flags & ts.NodeFlags.Const ? { fn: f, decl: d } : stop(`${theEntry} has to be a \`const\`: it could become another function`, d);
  };
  // Or the function that a route of a web server is given: `app.post('/refund', async (req, res) => { … })`. Nothing else can call that one, and it
  // doesn't matter what `app` does with it: a request is anything, from anyone, at any time.
  type Written = ts.ArrowFunction | ts.FunctionExpression | ts.FunctionDeclaration;
  const routed = (): { fn: Written; decl?: undefined } => {
    const all = routesIn(entryFile), [r, other] = all.filter((x) => x.name === config.entry.route); if (!r) return stop(`there is no route ${config.entry.route} in ${config.entry.file}${all.length ? `, only ${all.map((x) => x.name).join(', ')}` : ''}`);
    if (other) stop(`there are two routes ${r.name}`, other.handler); if (r.fn) return { fn: r.fn };
    // `const refund = async (req, res) => { … }` in the same function as the route. Whoever else calls it sends one more request.
    const d = symbolOf(strip(r.handler))?.declarations?.[0], i = d && ts.isVariableDeclaration(d) && d.parent.flags & ts.NodeFlags.Const && d.initializer ? strip(d.initializer) : d, local = d && !ts.isSourceFile(d.parent) && !ts.isSourceFile(d.parent.parent.parent);
    return local && i && (ts.isArrowFunction(i) || ts.isFunctionExpression(i) || ts.isFunctionDeclaration(i)) && i.body ? { fn: i } : stop(`${r.name} is handled by another function, so name that one in the settings: "entry": {"file": …, "function": "${r.handler.getText()}"}`, r.handler);
  };
  const entry = config.entry.route ? routed() : named();
  // `export function routes(app, { db, bank }) { app.post('/refund', …) }` is given the store, and then adds the routes. So its store is known by name, and
  // all that it does with it counts, like in a function that gives back the one that handles a request.
  const around = ((): Written | undefined => {
    if (!config.entry.route || !ready) return undefined; let most: Written | undefined; const names = [...Object.keys(config.effects).map((p) => p.split('.')[0]), ...(typeof config.limit === 'string' ? [config.limit] : [])];
    for (const name of names) for (const d of checker.resolveName(name, entry.fn.parent, ts.SymbolFlags.Value, false)?.declarations ?? []) {
      let f: ts.Node = d; while (!ts.isSourceFile(f) && !(ts.isFunctionLike(f) && f !== d)) f = f.parent; if (ts.isSourceFile(f)) continue;
      if (!(ts.isFunctionDeclaration(f) || ts.isArrowFunction(f) || ts.isFunctionExpression(f)) || !f.body) return stop(`\`${name}\` is made in something that isn't a function`, d); if (!most || f.pos < most.pos) most = f;
    }
    // which of the two would the claim be about?
    if (most && typeof config.limit === 'string') { const [near, top] = [entry.fn.parent, entryFile].map((at) => checker.resolveName(config.limit as string, at, ts.SymbolFlags.Variable, false)); if (near && top && near !== top) stop(`there are two \`${config.limit}\`: one at the top of ${config.entry.file}, and one around the route. Give one of them another name`, near.declarations?.[0]); }
    return most;
  })();
  const entryFn = around ?? entry.fn, entryDecl = around ? (ts.isFunctionDeclaration(around) ? around : ts.isVariableDeclaration(around.parent) && ts.isIdentifier(around.parent.name) ? around.parent : undefined) : entry.decl;
  const entryName = (entryDecl ?? (entryFn as ts.FunctionExpression)).name as ts.Identifier | undefined, entryBody = entryFn.body ?? stop(`${theEntry} is only declared here`, entryFn);
  // It gives back the function that handles one request, or it handles one request itself: `async function refund(order) { … }`. Then what it is given
  // is another value each time, and its store is something at the top of a file.
  const answer = around ? undefined : returnOf(entryBody), back = answer && strip(answer), plain = !around && (!!config.entry.route || (!!ready && !(back && ts.isArrowFunction(back)))), maker = plain ? undefined : entryFn;
  const handler = plain || around ? entry.fn : back && ts.isArrowFunction(back) ? back : stop(`${theEntry} has to give back the function that handles one request, as in \`return (…) => …\``, entryFn);
  const handlerName = around && (ts.isVariableDeclaration(handler.parent) ? handler.parent.name : handler.name), scope: ts.Node = plain ? entryFile : around ? handler.parent : answer!.parent;
  const inside = (n: ts.Node, of: ts.Node): boolean => { for (let x: ts.Node | undefined = n; x; x = x.parent) if (x === of) return true; return false; };
  const isConst = (d: ts.Declaration | undefined): boolean => {
    if (!d) return false;
    if (ts.isBindingElement(d)) { let p: ts.Node = d; while (ts.isBindingElement(p) || ts.isObjectBindingPattern(p) || ts.isArrayBindingPattern(p)) p = p.parent; return isConst(p as ts.Declaration); }
    if (ts.isVariableDeclaration(d)) return ts.isCatchClause(d.parent) || !!(d.parent.flags & ts.NodeFlags.Const);
    return ts.isParameter(d) || ts.isFunctionDeclaration(d);
  };
  if (turned) ts.forEachChild(entryFile, function look(n: ts.Node): void { if (ts.isIdentifier(n) && inClass(n.text) !== n.text && n.text !== turned.self && !symbolOf(n)) stop('the tool can\'t follow this', n); ts.forEachChild(n, look); });
  const assigned = new Set<ts.Symbol>(), setFields = new Set<ts.Symbol>(); // what is changed after it is made, and the fields that are
  // `var n` next to a parameter `n` is the same variable, with another value. A type or a namespace with the same name is something else.
  const isVariable = (d: ts.Node) => ts.isVariableDeclaration(d) || ts.isParameter(d) || ts.isBindingElement(d);
  const constant = (s: ts.Symbol | undefined): s is ts.Symbol => !!s && isConst(s.declarations?.find((d) => isVariable(d) || ts.isFunctionDeclaration(d))) && !assigned.has(s) && !(s.declarations!.filter((d) => isVariable(d) || ts.isFunctionDeclaration(d)).length > 1 && s.declarations!.some(isVariable));
  const walk = (n: ts.Node, f: (n: ts.Node) => void) => { f(n); ts.forEachChild(n, (c) => walk(c, f)); };
  const own = (n: ts.Node, f: (n: ts.Node) => boolean): boolean => { if (f(n)) return true; let r = false; ts.forEachChild(n, (c) => { if (!ts.isFunctionLike(c)) r ||= own(c, f); }); return r; };
  for (const [i, f] of (config.ignoreFiles ?? []).entries()) {
    if (!ts.sys.fileExists(ignored[i]) && !ts.sys.directoryExists(ignored[i])) stop(`there is no \`${f}\`, which "ignoreFiles" names`);
    const used = project.find((x) => isIgnored(x.fileName) && (x.fileName === ignored[i] || x.fileName.startsWith(`${ignored[i]}/`))); if (used) stop(`"ignoreFiles" names \`${f}\`, but another file of the program uses \`${path.relative(root, used.fileName).replace(/\\/g, '/')}\``);
  }
  for (const f of project) walk(f, (n) => {
    if (ts.isIdentifier(n) && isWritten(n)) { const s = symbolOf(n); if (s) assigned.add(s); }
    if ((ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) && isWritten(n)) { const s = checker.getSymbolAtLocation(ts.isPropertyAccessExpression(n) ? n.name : n.argumentExpression); if (s) setFields.add(s); }
  });
  // ---- what every file can use ----
  const isType = (n: ts.Node): boolean => ts.isPartOfTypeNode(n) || ts.isTypeQueryNode(n.parent) || ts.isTypeElement(n.parent) || ((ts.isImportSpecifier(n.parent) || ts.isExportSpecifier(n.parent)) && (n.parent.isTypeOnly || (ts.isImportSpecifier(n.parent) ? n.parent.parent.parent.isTypeOnly : n.parent.parent.parent.isTypeOnly))) || ts.isImportTypeNode(n.parent) || (ts.isQualifiedName(n.parent) && isType(n.parent)), up = (n: ts.Node): ts.Node => (ts.isParenthesizedExpression(n.parent) || ts.isNonNullExpression(n.parent) || ts.isAsExpression(n.parent) || ts.isSatisfiesExpression(n.parent) ? up(n.parent) : n);
  const onlyNames = (n: ts.Node): boolean => ts.isImportSpecifier(n.parent) || ts.isImportClause(n.parent) || ts.isNamespaceImport(n.parent) || ts.isNamespaceExport(n.parent) || ts.isExportSpecifier(n.parent) || ts.isExportAssignment(n.parent) || ((ts.isVariableDeclaration(n.parent) || ts.isFunctionDeclaration(n.parent) || ts.isClassDeclaration(n.parent) || ts.isInterfaceDeclaration(n.parent) || (ts.isBindingElement(n.parent) && n.parent.propertyName !== n)) && n.parent.name === n);
  // The store of a plain function, and also one that the entry is not given but imports, is there for every file, also under another name. So each
  // effect is followed to the thing itself: `shared` has what stands at the top of a file or is imported, with the path that the settings have for it.
  // For `db.claim`, that is `db`, or `claim` if `db` stands for a whole file.
  // If it is a function, everything else that the file exports belongs to the same store, but for plain values such as a number: `siblings`.
  const PLAIN_VALUE = ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.BigIntLike | ts.TypeFlags.Undefined | ts.TypeFlags.Null;
  const roots = new Map<string, ts.Symbol>(), shared = new Map<ts.Symbol, string>(), siblings = new Map<ts.Symbol, string>(), isFile = (s: ts.Symbol) => !!(s.flags & ts.SymbolFlags.ValueModule);
  const target = (s: ts.Symbol) => (s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s);
  const share = (s: ts.Symbol, p: string): void => { const had = shared.get(s); if (had !== undefined && had !== p) stop(`\`${had}\` and \`${p}\` are the same`, entryFn); shared.set(s, p); };
  // `p` must always be the same thing, and `rest` is what is called on it. It can be made of another thing, which others can use by its own name:
  // `{ bank: raw }`, `live ? raw : test`, `withLog(raw)`, `new Logged()` with `raw` in the class. Then that is shared as well. So is a function or a class
  // that it comes from, as in `getBank()`, because that gives it to others too. What can't be followed is in `unseen`: see `couldBeIt`.
  type Body = ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration | ts.ClassDeclaration | ts.ClassExpression;
  type Unseen = { p: string; method?: string; e: ts.Node; holder: ts.Type; declared: ts.Node[]; maker?: ts.Symbol };
  const madeIn: ts.Node[] = [], givers = new Set<ts.Symbol>(), kept = new Map<ts.Symbol, string>(), insideOf: ts.Node[] = [], unseen: Unseen[] = [], ofProject = new Set(project), topLevel = (d: ts.Node) => ts.isVariableDeclaration(d) && ts.isVariableStatement(d.parent.parent) && (ts.isSourceFile(d.parent.parent.parent) || (!!maker && d.parent.parent.parent === maker.body)); // or at the start of the entry, which makes its store there
  const isBody = (n: ts.Node): n is Body => ts.isClassLike(n) || ((ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isArrowFunction(n) || ts.isMethodDeclaration(n)) && !!n.body);
  const bodyOf = (n: ts.Node): Body | undefined => { // the function or the class of this project that `f`, `a.f` or `C` stands for
    const e = strip(n), s = symbolOf(ts.isPropertyAccessExpression(e) ? e.name : e), d = s?.declarations?.find((x) => ofProject.has(x.getSourceFile()) && (isBody(x) || (ts.isVariableDeclaration(x) && isConst(x) && x.initializer && isBody(strip(x.initializer))))); if (!d) return undefined; return isBody(d) ? d : strip((d as ts.VariableDeclaration).initializer!) as Body;
  };
  const newValues = (s: ts.Symbol): ts.Expression[] => { const out: ts.Expression[] = []; if (assigned.has(s)) for (const f of project) walk(f, (n) => { if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment && ts.isIdentifier(strip(n.left)) && symbolOf(strip(n.left)) === s) out.push(n.right); }); return out; };
  // What a store keeps in memory: `const seen = new Set()`, a `let`, or a list or a table that is changed, handed on, or has more in it than words and numbers.
  const CHANGE = new Set(['push', 'pop', 'shift', 'unshift', 'splice', 'sort', 'reverse', 'fill', 'copyWithin', 'add', 'set', 'delete', 'clear']), keeps = (s: ts.Symbol, d: ts.VariableDeclaration): boolean => {
    if (!isConst(d)) return true; const i = d.initializer && strip(d.initializer), type = checker.getTypeOfSymbol(s); if (!i) return false; if (/^(Weak)?(Set|Map)$/.test(type.symbol?.name ?? '')) return true; if (!checker.isArrayType(type) && !ts.isObjectLiteralExpression(i)) return false;
    let yes = false; walk(i, (n) => { if (ts.isNewExpression(n)) yes = true; }); for (const f of project) walk(f, (n) => { if (!ts.isIdentifier(n) || symbolOf(n) !== s) return; let at: ts.Node = n; while ((ts.isPropertyAccessExpression(at.parent) || ts.isElementAccessExpression(at.parent)) && at.parent.expression === at) { at = at.parent; if (isWritten(at) || (ts.isPropertyAccessExpression(at) && CHANGE.has(at.name.text) && ts.isCallExpression(at.parent))) yes = true; } if (ts.isDeleteExpression(at.parent) || (ts.isCallExpression(at.parent) && at.parent.arguments.some((a) => a === at) && !(checker.getTypeAtLocation(at).flags & PLAIN_VALUE))) yes = true; }); return yes;
  };
  const steady = (s: ts.Symbol, p: string, rest: string[], first = true): void => {
    const d = s.declarations?.find((x) => isVariable(x) || ts.isFunctionDeclaration(x) || ts.isClassDeclaration(x)); if (!d) return stop(`the tool can't see what \`${p}\` is`, entryFn);
    if (first && (assigned.has(s) || !(ts.isClassDeclaration(d) || constant(s)))) stop(`\`${p}\` has to be a \`const\`: it could become another one`, d);
    let of: ts.Node = d; while (ts.isBindingElement(of) || ts.isBindingName(of)) of = of.parent; const made = ts.isVariableDeclaration(of) && of.initializer && strip(of.initializer);
    const another = (e: ts.Node) => stop(`\`${p}\` is another name for \`${e.getText()}\`, and what is done with that isn't looked at`, d), whole = [p, ...rest].join('.'), method = rest.at(-1), on = method ? whole.slice(0, -method.length - 1) : p;
    const given = new Map<ts.Symbol, ts.Node>(), looked = new Set<ts.Node>(), leads = new Set<ts.Node>(); let followed = 0;
    const hide = (e: ts.Node, p: string, rest: string[]): void => {
      let holder = checker.getNonNullableType(checker.getAwaitedType(checker.getTypeAtLocation(e)) ?? checker.getTypeAtLocation(e)); for (const x of rest.slice(0, -1)) { const m = checker.getPropertyOfType(holder, x); if (m) holder = checker.getNonNullableType(checker.getTypeOfSymbol(m)); }
      // `getFirestore()` or `mysql.createPool()`, from a package: that makes one, and the same call elsewhere can give the same one.
      const c = strip(e), f = ts.isCallExpression(c) ? strip(c.expression) : undefined, by = f && symbolOf(ts.isPropertyAccessExpression(f) ? f.name : f), outside = !!f && !!by?.declarations?.length && !by.declarations.some((x) => ofProject.has(x.getSourceFile()) && !(ts.isFunctionDeclaration(x) && !x.body))
        && (ts.isIdentifier(f) ? !by.declarations.some((x) => isVariable(x) && ofProject.has(x.getSourceFile())) : ts.isPropertyAccessExpression(f) && ts.isIdentifier(f.expression) && !!((checker.getSymbolAtLocation(f.expression)?.flags ?? 0) & ts.SymbolFlags.Alias) && !ofProject.has(symbolOf(f.expression)?.declarations?.[0]?.getSourceFile()!));
      const m = rest.at(-1); unseen.push({ ...(outside ? { maker: by } : {}), p: on, ...(m ? { method: m } : {}), e, holder, declared: (m && checker.getPropertyOfType(holder, m)?.declarations) || [] });
    };
    const follow = (n: ts.Node, p: string, rest: string[]): void => {
      const t = symbolOf(n), at = t?.declarations?.[0]; if (!t || !at || t === s || program.isSourceFileDefaultLibrary(at.getSourceFile())) return;
      let v: ts.Node = at; while (ts.isBindingElement(v) || ts.isBindingName(v)) v = v.parent;
      if (ts.isParameter(v) && v.parent === maker) { followed++; if (!madeIn.includes(made || d)) madeIn.push(made || d); return share(t, p); } // given to the entry, which can use it by its own name too
      if (ts.isParameter(v) || (ts.isVariableDeclaration(v) && !topLevel(v) && ofProject.has(v.getSourceFile()))) { // of a function that gives the store
        if (looked.has(at)) return; looked.add(at); const from = ts.isParameter(v) ? given.get(t) : v === at ? (v as ts.VariableDeclaration).initializer : undefined, all = [...(from ? [from] : []), ...newValues(t)]; if (!all.length || v !== at) hide(n, p, rest); for (const x of all) values(x, p, rest); return;
      }
      followed++; if (!madeIn.includes(made || d)) madeIn.push(made || d); if (shared.get(t) === p) return; share(t, p); steady(t, p, rest, false);
    };
    // Goes into a function or a class that the store comes from or uses. If that leads to something that is shared, so does everybody else who uses it.
    const enter = (b: Body, name: ts.Node, go: () => void): void => {
      const t = symbolOf(ts.isPropertyAccessExpression(name) ? name.name : name), had = followed; if (looked.has(b)) { if (leads.has(b)) followed++; return; } looked.add(b); insideOf.push(b); go();
      if (followed > had) { leads.add(b); madeIn.push(b); if (t && t !== s) { const was = shared.get(t); if (was === undefined) { shared.set(t, on); givers.add(t); } } }
    };
    // Anything in `x` that is called the same way, such as `withLog(raw)` if `raw` has a `refund` too, and what is kept in memory. All that a class makes
    // share what stands next to it, what is `static`, and what its constructor gives back.
    const keep = (t: ts.Symbol) => { followed++; if (!madeIn.includes(made || d)) madeIn.push(made || d); if (!shared.has(t)) kept.set(t, on); };
    const within = (x: ts.Node): void => walk(x, (n) => {
      if (!ts.isIdentifier(n) || isType(n) || (ts.isPropertyAssignment(n.parent) && n.parent.name === n)) return; const named = ts.isPropertyAccessExpression(n.parent) && n.parent.name === n, t = symbolOf(n), v = t?.valueDeclaration; if (!t || !v || t === s) return;
      const has = (x: ts.Node) => !!method && !!checker.getPropertyOfType(checker.getTypeAtLocation(x), method); let from: ts.Node = v; while (ts.isBindingElement(from) || ts.isBindingName(from)) from = from.parent;
      if (!named && (topLevel(from) || (ts.isParameter(from) && from.parent === maker)) && ofProject.has(v.getSourceFile())) {
        if (has(n)) return follow(n, on, [method!]); if (topLevel(v) && (kept.has(t) || keeps(t, v as ts.VariableDeclaration))) keep(t);
        for (let x: ts.Node = up(n); ts.isPropertyAccessExpression(x.parent) && x.parent.expression === x; x = up(x.parent)) if (has(x.parent)) { followed++; if (!madeIn.includes(made || d)) madeIn.push(made || d); if (!shared.has(t)) { shared.set(t, on); givers.add(t); } break; } // `all.raw.refund(o)`
      }
      if (ts.isPropertyDeclaration(v) && ofProject.has(v.getSourceFile()) && ts.getCombinedModifierFlags(v) & ts.ModifierFlags.Static && !(ts.getCombinedModifierFlags(v) & ts.ModifierFlags.Readonly && checker.getTypeOfSymbol(t).flags & PLAIN_VALUE)) keep(t);
      const b = bodyOf(n); if (b && !inside(n, b)) enter(b, n, () => within(b));
    });
    const values = (x: ts.Node, p: string, rest: string[]): void => { // what `x` can be, which is `p`, and then `rest` of it
      const e = strip(x); if (ts.isIdentifier(e)) return follow(e, p, rest); if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) another(e);
      if (ts.isConditionalExpression(e)) { values(e.whenTrue, p, rest); values(e.whenFalse, p, rest); } else if (ts.isAwaitExpression(e)) values(e.expression, p, rest);
      else if (ts.isBinaryExpression(e)) { values(e.left, p, rest); values(e.right, p, rest); }
      else if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === 'bind') values(e.expression.expression, p, rest);
      else if (ts.isCallExpression(e) && /^Object\.\w+$/.test(e.expression.getText())) for (const a of e.arguments) values(a, p, rest);
      else if (ts.isObjectLiteralExpression(e) && rest.length) for (const m of e.properties) {
        if (ts.isSpreadAssignment(m)) { values(m.expression, p, rest); continue; } if (!ts.isComputedPropertyName(m.name) && (m.name as ts.Identifier).text !== rest[0]) continue;
        if (ts.isShorthandPropertyAssignment(m)) follow(m.name, `${p}.${rest[0]}`, rest.slice(1)); else if (ts.isPropertyAssignment(m)) values(m.initializer, `${p}.${rest[0]}`, rest.slice(1)); else within(m);
      } else if (ts.isCallExpression(e)) {
        const b = bodyOf(e.expression), back: ts.Expression[] = []; if (!b || ts.isClassLike(b)) { within(e); return hide(e, p, rest); }
        b.parameters.forEach((a, i) => { const t = ts.isIdentifier(a.name) ? symbolOf(a.name) : undefined, v = e.arguments[i] ?? a.initializer; if (t && v && !a.dotDotDotToken) given.set(t, v); });
        enter(b, strip(e.expression), () => { if (!ts.isBlock(b.body!)) back.push(b.body!); else own(b.body!, (n) => { if (ts.isReturnStatement(n) && n.expression) back.push(n.expression); return false; }); if (!back.length || b.asteriskToken) hide(e, p, rest); for (const r of back) values(r, p, rest); });
        for (const a of e.arguments) within(a);
      } else { within(e); if (!(ts.isNewExpression(e) || isBody(e) || ts.isLiteralExpression(e) || ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e))) hide(e, p, rest); }
    };
    insideOf.push(rest.length ? made || d : d.getSourceFile());
    if (!made) { if (ts.isClassDeclaration(d) || ts.isFunctionDeclaration(d)) within(d); return; } if (!first) for (const x of newValues(s)) values(x, p, rest); if (ts.isIdentifier(made) && first) another(made);
    if (of !== d && (ts.isObjectLiteralExpression(made) || ts.isArrayLiteralExpression(made))) stop(`\`${p}\` has to be made in a \`const\` of its own`, d);
    // `const { bank, again } = make()`: what was made together can share what is inside
    if (of !== d && ts.isVariableDeclaration(of)) walk(of.name, (n) => { if (!ts.isBindingElement(n) || !ts.isIdentifier(n.name)) return; const t = checker.getSymbolAtLocation(n.name); if (t && t !== s && !(checker.getTypeOfSymbol(t).flags & PLAIN_VALUE)) siblings.set(t, n.name.text); });
    values(made, p, rest);
  };
  // Whether the entry is given this: as a parameter, or a part of one, as in `const bank = o.bank`. Then only its name is known. What the entry makes itself is followed.
  const isGivenTo = (d: ts.Node): boolean => {
    while (ts.isBindingElement(d) || ts.isBindingName(d)) d = d.parent; if (!ts.isVariableDeclaration(d)) return true; if (!d.initializer) return stop('this stands for more than one thing, or for one that comes later, so the tool can\'t follow it', d); let e = strip(d.initializer); while (ts.isPropertyAccessExpression(e)) e = strip(e.expression);
    const of = ts.isIdentifier(e) ? symbolOf(e)?.declarations?.[0] : undefined; return !!of && inside(of, maker!) && isGivenTo(of);
  };
  // `const bank = o.bank` or `const { bank } = o`: then `o.bank` is the same one.
  const partsOfGiven = new Map<ts.Symbol, string>(), partOf = (s: ts.Symbol): ts.Symbol | undefined => {
    const d = s.declarations?.[0]; if (d && ts.isBindingElement(d)) { let of: ts.Node = d; while (ts.isBindingElement(of) || ts.isBindingName(of)) of = of.parent; const name = d.propertyName ?? d.name; return ts.isVariableDeclaration(of) && ts.isIdentifier(name) ? checker.getPropertyOfType(checker.getTypeAtLocation(d.parent), name.text) : undefined; }
    const e = d && ts.isVariableDeclaration(d) && d.initializer ? strip(d.initializer) : undefined; return e && ts.isPropertyAccessExpression(e) ? checker.getSymbolAtLocation(e.name) : undefined;
  };
  // Given, and by this name only: not with a default that somebody else can have too, and not through `arguments`.
  const onlyGiven = (s: ts.Symbol): void => {
    const other = (e: ts.Expression | undefined, d: ts.Node) => { if (e) walk(e, (n) => { if (ts.isIdentifier(n) && !isType(n) && !(ts.isPropertyAssignment(n.parent) && n.parent.name === n) && symbolOf(n)?.declarations?.some((x) => ofProject.has(x.getSourceFile()))) stop(`\`${s.name}\` can also be \`${e.getText()}\`, and what is done with that isn't looked at`, d); }); };
    for (let d: ts.Node = s.declarations![0]; ts.isBindingElement(d) || ts.isBindingName(d) || ts.isParameter(d); d = d.parent) { if (!ts.isBindingName(d)) other(d.initializer, d); if (ts.isParameter(d)) break; }
    walk(maker!, (n) => { if (!ts.isIdentifier(n) || n.text !== 'arguments' || !ts.isExpression(n) || ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) return; let f: ts.Node = n.parent; while (f !== maker && (ts.isArrowFunction(f) || !ts.isFunctionLike(f))) f = f.parent; if (f === maker) stop(`\`${s.name}\` is in \`arguments\` too, and what is done with that isn't looked at`, n); });
  };
  // What such a store was taken out of: `o`, and `x` in `o.x.bank`. Whoever gets that has the store too.
  const holdsGiven = new Map<ts.Symbol, string>(), holdersOf = (s: ts.Symbol): void => {
    let d: ts.Node = s.declarations![0]; while (ts.isBindingElement(d) || ts.isBindingName(d)) d = d.parent; let e = ts.isVariableDeclaration(d) && d.initializer ? strip(d.initializer) : undefined; if (e && !ts.isBindingElement(s.declarations![0]) && ts.isPropertyAccessExpression(e)) e = strip(e.expression);
    for (; e; e = ts.isPropertyAccessExpression(e) ? strip(e.expression) : undefined) { const h = checker.getSymbolAtLocation(ts.isPropertyAccessExpression(e) ? e.name : e); if (h) holdsGiven.set(h, s.name); }
  };
  if (ready) for (const p of Object.keys(config.effects)) {
    const parts = p.split('.'), names = (n: ts.BindingName): string[] => (ts.isIdentifier(n) ? [n.text] : n.elements.flatMap((x) => (ts.isOmittedExpression(x) ? [] : names(x.name))));
    if (plain && entryFn.parameters.some((x) => names(x.name).includes(parts[0]))) stop(`${theEntry} is given \`${parts[0]}\`, so it has to give back the function that handles one request, as in \`return (…) => …\``, entryFn);
    const first = checker.resolveName(parts[0], scope, ts.SymbolFlags.Value, false); if (maker && (!first || first.declarations?.some((d) => inside(d, maker) && isGivenTo(d)))) { if (first) onlyGiven(first); const part = first && partOf(first); if (part) { partsOfGiven.set(part, parts[0]); holdersOf(first!); } continue; } if (!first) return stop(`there is no \`${parts[0]}\` at the top of ${config.entry.file}, which the settings name`);
    let s = target(first), n = 1; roots.set(parts[0], s);
    for (; isFile(s) && n < parts.length; n++) { const x = checker.getExportsOfModule(s).find((x) => x.name === parts[n]); if (!x) return stop(`there is no \`${parts.slice(0, n + 1).join('.')}\`, which the settings name`); s = target(x); }
    if (isFile(s)) stop(`\`${p}\` is a whole file`, entryFn); const at = parts.slice(0, n).join('.'); share(s, at); steady(s, at, parts.slice(n));
    if (n < parts.length) continue; let from: ts.Symbol | undefined = undefined, d: ts.Node | undefined = first.declarations?.[0]; for (let x = target(first), i = 1; isFile(x) && i < n; i++) { from = x; x = target(checker.getExportsOfModule(x).find((y) => y.name === parts[i])!); }
    if (!from) { while (d && !ts.isImportDeclaration(d)) d = d.parent; from = d && checker.getSymbolAtLocation(d.moduleSpecifier); } if (!from) continue;
    for (const x of checker.getExportsOfModule(from)) { const t = target(x), at = x.valueDeclaration ?? t.valueDeclaration; if (at && !isFile(t) && !(checker.getTypeOfSymbolAtLocation(t, at).flags & PLAIN_VALUE)) siblings.set(t, [...parts.slice(0, n - 1), x.name].join('.')); }
  }
  for (const s of shared.keys()) siblings.delete(s);
  // ---- who calls a function ----
  // Each place that names something, by what it names: its symbol, where that is made, and for `export default f` also what stands for `f`. In the order of the files, and made once.
  type Index = Map<ts.Symbol | ts.Node, { n: ts.Node; i: number }[]>; let index: Index | undefined; const keys = new Map<ts.Symbol, (ts.Symbol | ts.Node)[]>();
  const keysOf = (s: ts.Symbol): (ts.Symbol | ts.Node)[] => { let k = keys.get(s); if (!k) { const d = s.declarations?.[0], e = d && ts.isExportAssignment(d) ? strip(d.expression) : undefined, of = e && symbolOf(e); keys.set(s, k = [s, ...(d ? [d] : []), ...(e ? [e] : []), ...(of && of !== s ? [of] : [])]); } return k; };
  const namesAt = (): Index => {
    if (index) return index; const all: Index = index = new Map(); let i = 0; const put = (n: ts.Node, s: ts.Symbol | undefined): void => { if (s) for (const k of keysOf(target(s))) { const l = all.get(k); if (l) l.push({ n, i }); else all.set(k, [{ n, i }]); } i++; };
    for (const file of everyFile) walk(file, (n) => {
      if (ts.isBindingElement(n) && ts.isObjectBindingPattern(n.parent)) { const k = n.propertyName ?? n.name; if (ts.isIdentifier(k) || ts.isStringLiteralLike(k)) put(n, checker.getPropertyOfType(checker.getTypeAtLocation(n.parent), k.text)); return; } // `const { routes } = await import('./routes.js')`
      if (ts.isIdentifier(n) ? !isType(n) && !onlyNames(n) && !onlyAsks(n) && !((ts.isFunctionExpression(n.parent)) && n.parent.name === n) : ts.isStringLiteralLike(n) && ts.isElementAccessExpression(n.parent)) put(n, symbolOf(n));
    }); return all;
  };
  // `all`: also in the files that only use the program
  const usesOf = (f: ts.Node, all = false): { refs: ts.Node[]; named: boolean } => {
    const at = up(f).parent, v = ts.isVariableDeclaration(at) && ts.isIdentifier(at.name) ? at : undefined, name = v ? v.name : (f as ts.FunctionDeclaration).name, t = name ? symbolOf(name) : (f as unknown as { symbol?: ts.Symbol }).symbol, found = new Map([t, f].flatMap((k) => (k && namesAt().get(k)) ?? []).map((x) => [x.i, x.n]));
    return { refs: [...found].sort((a, b) => a[0] - b[0]).map(([, n]) => n).filter((n) => all || !isLeftOut(n)), named: !!name || ts.isExportAssignment(at) || !!(ts.getCombinedModifierFlags(f as ts.Declaration) & ts.ModifierFlags.Default) };
  };
  const callee = (r: ts.Node): ts.Node => up((ts.isPropertyAccessExpression(r.parent) && r.parent.name === r) || (ts.isElementAccessExpression(r.parent) && r.parent.argumentExpression === r) ? r.parent : r);
  // ---- memory that each call has for itself ----
  // `const seen = new Set()` in `routes(app, bank)`: if that is called twice, each of the two has its own `seen`, and doesn't know what the other one paid.
  // So whatever looks or remembers, and is made in there, needs a function that runs only once: nobody calls it again, in a loop, or for each request.
  // A store that is given can be another one each time too: `routes(v1, bank, new Set())`, or `seen = new Set()` as what it is if nobody gives one. So
  // each call has to give the same one, or there is only one call.
  const ownMemory = new Map<string, ts.Node>(), givenMemory = new Map<string, ts.Node>();
  // which part of which parameter: `o.x.seen`, `{ x: { seen } }` or `const { seen } = o.x`
  const partGiven = (first: ts.Node): { param: ts.ParameterDeclaration; at: string[]; or: boolean } | undefined => {
    const at: string[] = []; let d = first, or = false;
    for (let n = 0; n < 20; n++) {
      for (; ts.isBindingElement(d) || ts.isBindingName(d); d = d.parent) if (ts.isBindingElement(d)) { const k = d.propertyName ?? d.name; if (d.dotDotDotToken || !ts.isObjectBindingPattern(d.parent) || !(ts.isIdentifier(k) || ts.isStringLiteralLike(k))) return undefined; at.unshift(k.text); or ||= !!d.initializer; }
      if (ts.isParameter(d)) return d.dotDotDotToken ? undefined : { param: d, at, or: or || !!d.initializer }; let e = ts.isVariableDeclaration(d) && d.initializer ? strip(d.initializer) : undefined;
      for (; e && ts.isPropertyAccessExpression(e); e = strip(e.expression)) at.unshift(e.name.text); const of = e && symbolOf(e)?.declarations?.[0]; if (!of) return undefined; d = of;
    }
    return undefined;
  };
  // A name for the one thing that `x`, or the part `at` of it, always is, such as a `const` at the top of a file. Nothing if it can be another one each time.
  // `runners`: the functions in between, for which it counts who calls them. `changing`: parts that are set later, or worked out each time.
  const runners = new Set<ts.Node>(), changing = new Set<string>(); let changesAny = false;
  const isLibrary = (c: ts.CallExpression, of: RegExp): boolean => { const d = checker.getResolvedSignature(c)?.declaration; return !!d && program.isSourceFileDefaultLibrary(d.getSourceFile()) && (of.test((d.parent as { name?: ts.Node }).name?.getText() ?? '') || of.test((d.parent?.parent as { name?: ts.Node } | undefined)?.name?.getText() ?? '')); };
  const isListOf = (t: ts.Type): boolean => !Object.values(config.effects).includes('mark') && (checker.isArrayType(t) || (/^(Map|Set|Date)$/.test(t.symbol?.name ?? '') && !!t.symbol.declarations?.every((d) => program.isSourceFileDefaultLibrary(d.getSourceFile())))); // a list can be a store only if it is told what to remember
  // The names that are set by `x['bank'] = …`, `Object.assign(x, { bank })` and the like. Nothing for a name that isn't known.
  const putBy = (n: ts.Node): (string | undefined)[] => {
    if (ts.isElementAccessExpression(n) && isWritten(n)) { const k = n.argumentExpression, t = checker.getTypeAtLocation(n.expression), by = checker.getTypeAtLocation(k), keys = by.isUnion() ? by.types : [by], of = t.getStringIndexType(); if (ts.isStringLiteralLike(k)) return [k.text];
      if (keys.every((x) => x.flags & (ts.TypeFlags.NumberLike | ts.TypeFlags.ESSymbolLike))) return []; if (keys.every((x) => x.isStringLiteral())) return keys.map((x) => (x as ts.StringLiteralType).value); return of && (of.isUnion() ? of.types : [of]).every((x) => x.flags & PLAIN_VALUE || (x.getCallSignatures().length > 0 && !x.getProperties().length) || isListOf(x)) ? [] : [undefined]; } // a list of counts by name, `Record<string, number>`, has no store in it
    if (!ts.isCallExpression(n)) return []; const by = checker.getResolvedSignature(n)?.declaration, first = n.arguments[0] && strip(n.arguments[0]), names = (a: ts.Node): (string | undefined)[] => { const t = checker.getTypeAtLocation(a); return t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.TypeParameter | ts.TypeFlags.NonPrimitive) || ts.isSpreadElement(a) ? [undefined] : t.getProperties().map((x) => x.name); };
    if (by && !ofProject.has(by.getSourceFile()) && !program.isSourceFileDefaultLibrary(by.getSourceFile())) return first && (ts.isIdentifier(first) || ts.isPropertyAccessExpression(first)) ? n.arguments.slice(1).flatMap((a) => { const to = checker.getTypeAtLocation(first); return ts.isFunctionLike(strip(a)) ? [] : names(a).filter((x) => x !== undefined && !!checker.getPropertyOfType(to, x)); }) : []; // `merge(settings, { bank })` of a package
    if (!isLibrary(n, /^(ObjectConstructor|Reflect)$/)) return []; const name = (checker.getResolvedSignature(n)!.declaration as { name?: ts.Node }).name?.getText() ?? '', k = n.arguments[1];
    if (/^(defineProperty|set)$/.test(name)) return [k && ts.isStringLiteralLike(k) ? k.text : undefined]; if (!/^(assign|defineProperties)$/.test(name) || (n.arguments[0] && ts.isObjectLiteralExpression(strip(n.arguments[0])))) return []; // `Object.assign({}, x)` changes nothing that was there
    return n.arguments.slice(1).flatMap(names);
  };
  let worksOut = false; // does the project make a `Proxy`, or parts that are worked out each time? Then `settings.store` can be another one each time, if it isn't seen how `settings` is made
  if (ready && maker) for (const f of project) walk(f, (n) => {
    if (ts.isCallExpression(n) || ts.isNewExpression(n)) { const by = checker.getResolvedSignature(n)?.declaration, name = (by as { name?: ts.Node } | undefined)?.name?.getText() ?? ''; if (by && program.isSourceFileDefaultLibrary(by.getSourceFile()) && ([by.parent, by.parent?.parent].some((x) => (x as { name?: ts.Node } | undefined)?.name?.getText() === 'ProxyConstructor') || (/^(defineProperty|defineProperties|setPrototypeOf)$/.test(name) || (name === 'create' && (n.arguments?.length ?? 0) > 1)))) worksOut = true; }
    if (ts.isGetAccessor(n)) changing.add(n.name.getText()); for (const x of putBy(n)) if (x === undefined) changesAny = true; else changing.add(x);
    if (!ts.isPropertyAccessExpression(n) || !isWritten(n)) return; let at: ts.Node = n; while (!ts.isSourceFile(at) && !ts.isFunctionLike(at)) at = at.parent;
    if (!(n.expression.kind === ts.SyntaxKind.ThisKeyword && ts.isConstructorDeclaration(at))) changing.add(n.name.text);
  });
  const numbers = new Map<ts.Symbol, number>(), numberOf = (s: ts.Symbol, at: string[]): string => { if (!numbers.has(s)) numbers.set(s, numbers.size); return [numbers.get(s), ...at].join('.'); }, always = (x: ts.Node, at: string[], been: ts.Node[] = []): string | undefined => {
    const e = strip(x), next = [...been, e]; if (been.includes(e)) return undefined;
    if (ts.isObjectLiteralExpression(e) && at.length) {
      const named = e.properties.filter((m) => m.name && !ts.isComputedPropertyName(m.name) && (m.name as ts.Identifier).text === at[0]), other = e.properties.filter((m) => !m.name || ts.isComputedPropertyName(m.name)), m = named[0];
      if (!m) return other.length === 1 && ts.isSpreadAssignment(other[0]) ? always(other[0].expression, at, next) : undefined; if (named.length > 1 || other.some((o) => o.pos > m.pos)) return undefined;
      return ts.isPropertyAssignment(m) ? always(m.initializer, at.slice(1), next) : ts.isShorthandPropertyAssignment(m) ? always(m.name, at.slice(1), next) : undefined;
    }
    if (ts.isIdentifier(e)) { const s = symbolOf(e); return s && alwaysOf(s, at, next); } if (!ts.isPropertyAccessExpression(e)) return undefined;
    const s = symbolOf(e.name), d = s?.declarations?.[0]; return s && d && ts.isVariableDeclaration(d) ? alwaysOf(s, at, next) : always(e.expression, [e.name.text, ...at], next); // `things.seen`, of a whole file
  };
  const alwaysOf = (s: ts.Symbol, at: string[], been: ts.Node[]): string | undefined => {
    if (isFile(s)) { const x = checker.getExportsOfModule(s).find((x) => x.name === at[0]); return x && alwaysOf(target(x), at.slice(1), been); }
    const d = s.declarations?.[0]; if (!d) return undefined;
    const names: string[] = []; let v: ts.Node = d, plainly = true; for (; ts.isBindingElement(v) || ts.isBindingName(v); v = v.parent) if (ts.isBindingElement(v)) { const k = v.propertyName ?? v.name; if (!ts.isObjectBindingPattern(v.parent) || v.dotDotDotToken || v.initializer || !ts.isIdentifier(k)) plainly = false; else names.unshift(k.text); } if (!plainly || !constant(s) || [...names, ...at].some((n) => changesAny || changing.has(n))) return undefined;
    if (ts.isParameter(v)) { // each call of that function has to give the same one as well
      const f = v.parent, i = f.parameters.indexOf(v); if (v.initializer || v.dotDotDotToken || !(ts.isFunctionDeclaration(f) || ts.isArrowFunction(f) || ts.isFunctionExpression(f))) return undefined; const { refs, named } = usesOf(f), to = up(f).parent; if (!named || !(ts.isFunctionDeclaration(f) || ts.isVariableDeclaration(to) || ts.isExportAssignment(to))) return undefined; runners.add(f); if (!refs.length) return numberOf(s, at); // nobody here calls it: then the proof is about one call
      const from = refs.map((r) => { const e = callee(r), c = e.parent, a = ts.isCallExpression(c) && c.expression === e ? c.arguments[i] : undefined; return a && !(c as ts.CallExpression).arguments.some(ts.isSpreadElement) ? always(a, [...names, ...at], been) : undefined; }); return from.every((x) => x && x === from[0]) ? from[0] : undefined;
    }
    if (!ts.isVariableDeclaration(v)) return undefined; const i = v.initializer && strip(v.initializer); if (at.length && worksOut && i && (ts.isCallExpression(i) || ts.isNewExpression(i))) return undefined;
    if (v !== d) { const x = checker.getPropertyOfType(checker.getTypeAtLocation(d.parent), names.at(-1)!), t = x && target(x), y = t?.declarations?.[0]; if (t && t !== s && y && ts.isVariableDeclaration(y)) return alwaysOf(t, at, been); } // `const { seen } = await import('./things.js')`
    if (i && ((ts.isIdentifier(i) || ts.isPropertyAccessExpression(i)) || (ts.isObjectLiteralExpression(i) && names.length + at.length))) { const r = always(i, [...names, ...at], been); if (r) return r; }
    for (let x: ts.Node = v; !ts.isSourceFile(x); x = x.parent) if (ts.isFunctionLike(x) || ts.isIterationStatement(x, false) || ts.isClassLike(x)) return undefined; return numberOf(s, at);
  };
  if (ready && maker) {
    const GOALS = /^(send|sendFor|pay|takeOut|tryTakeOut)$/, oneStore = new Set(Object.keys(config.effects).map((p) => p.split('.')[0])).size === 1;
    for (const [p, role] of Object.entries(config.effects)) {
      const name = p.split('.')[0], d = checker.resolveName(name, scope, ts.SymbolFlags.Value, false)?.declarations?.[0];
      if (d && !GOALS.test(role) && !(config.claim === 'balance' && oneStore) && inside(d, maker)) (isGivenTo(d) ? givenMemory : ownMemory).set(name, d); // accounts of its own are no problem: then nothing else is taken from
    }
    // Is `x` a function, or a list of them, as in `app.get(path, ...handlers)`? `post(path, data)` of a client takes none.
    const isHandler = (x: ts.Type, been: ts.Type[] = []): boolean => { if (been.includes(x)) return false; const of = checker.getBaseConstraintOfType(x) ?? x, next = [...been, x]; return of.getCallSignatures().length > 0 || (of.isUnionOrIntersection() && of.types.some((y) => isHandler(y, next))) || ((checker.isArrayType(of) || checker.isTupleType(of)) && checker.getTypeArguments(of as ts.TypeReference).some((y) => isHandler(y, next))); };
    const getsServer = (f: ts.SignatureDeclaration): boolean => { const t = f.parameters[0] && checker.getTypeAtLocation(f.parameters[0]); const has = (n: string) => { const m = t && checker.getPropertyOfType(t, n); return !!m && checker.getTypeOfSymbolAtLocation(m, f).getCallSignatures().some((c) => c.parameters.some((q) => isHandler(checker.getTypeOfSymbolAtLocation(q, f)))); }; return has('register') || (has('get') && has('post')); }; // and not `orders.register((order) => …)`
    const once = (store: string, from: ts.Node, been: ts.Node[] = []): void => {
      const no = (why: string, n: ts.Node): never => stop(`\`${store}\` is ${givenMemory.has(store) ? 'given to a function, and the tool can\'t see that each call gives it the same one. Another one' : 'made in a function, so each call of that has its own, and'} doesn't know what the others did. ${why} Make \`${store}\` at the top of a file${givenMemory.has(store) ? ' and give that to each call' : ''}, or call the function once, when the program starts. If this is only a test, name its file in the settings: "ignoreFiles"`, n);
      for (let x = from; !ts.isSourceFile(x); x = x.parent) {
        const p = x.parent; if (ts.isIterationStatement(p, false) && !((ts.isForStatement(p) && p.initializer === x) || ((ts.isForOfStatement(p) || ts.isForInStatement(p)) && p.expression === x))) no('This is in a loop.', from);
        if (ts.isPropertyDeclaration(p) && !(ts.getCombinedModifierFlags(p) & ts.ModifierFlags.Static)) no('This runs for each object of the class.', from); if (!ts.isFunctionLike(p)) continue;
        if (!(ts.isFunctionDeclaration(p) || ts.isFunctionExpression(p) || ts.isArrowFunction(p))) no('The tool can\'t see how often this runs.', from); if (been.includes(p)) no('This calls itself.', from); runners.add(p);
        const top = up(p), to = top.parent, { refs, named } = usesOf(p), arg = (n: ts.Node, c: ts.Node) => ts.isCallExpression(c) && c.arguments[0] === n && ts.isPropertyAccessExpression(c.expression) && c.expression.name.text === 'register' && !bodyOf(c.expression) && getsServer(p); // `app.register(routes, { bank })` runs it once
        const inPlace = !ts.isFunctionDeclaration(p) && !ts.isVariableDeclaration(to) && !ts.isExportAssignment(to); if (inPlace && !refs.length && ((ts.isCallExpression(to) && to.expression === top) || arg(top, to))) continue; // `(() => { … })()`
        if (!named || inPlace) no('The tool can\'t see how often this runs.', p); if (!refs.length && p === maker) return; if (!refs.length) no(`Nothing here calls the function around it, so the tool can't see how often it runs.`, from);
        if (refs.length > 1) no(`It is called more than once: here, and in ${where(refs[0])}.`, refs[1]);
        const r = refs[0], e = callee(r); if (!(ts.isCallExpression(e.parent) && e.parent.expression === e) && !arg(e, e.parent)) no('The function is handed on here, so the tool can\'t see how often it runs.', r);
        return once(store, e.parent, [...been, p]);
      }
    };
    for (const [name, d] of ownMemory) once(name, d);
    for (const [name, d] of givenMemory) {
      const g = partGiven(d), from = !g || g.param.parent !== maker ? [] : usesOf(maker).refs.map((r) => {
        const e = callee(r), c = e.parent; if (!ts.isCallExpression(c) || c.arguments.some(ts.isSpreadElement)) return undefined; const a = c.expression === e ? c.arguments[maker.parameters.indexOf(g.param)] : c.arguments[0] === e && maker.parameters.indexOf(g.param) === 1 ? c.arguments[1] : undefined;
        if (!a) return undefined; let t = checker.getTypeAtLocation(a); for (const n of g.at) { const m = checker.getPropertyOfType(t, n); if (!m) return undefined; t = checker.getTypeOfSymbol(m); } const maybe = g.or && !(t.flags & ts.TypeFlags.Any) && checker.getNonNullableType(t) !== t; return maybe ? undefined : always(a, g.at);
      });
      if (!(from.length && from.every((x) => x && x === from[0]))) once(name, d);
    }
  }
  // ---- where a store that is given comes from ----
  // `routes(app, { db, bank: raw })`: `raw` is the bank. Files that the program doesn't have can import it too.
  const sources = new Map<ts.Symbol, string>(), givenCalls = new Map<string, string>(), givenBy: [name: string, method: string][] = [];
  if (ready && maker) for (const p of Object.keys(config.effects)) {
    const name = p.split('.')[0], first = checker.resolveName(name, scope, ts.SymbolFlags.Value, false)?.declarations?.[0], method = p.split('.').at(-1)!, been = new Set<ts.Node>(); if (!first || !inside(first, maker) || !isGivenTo(first)) continue;
    givenCalls.set(method, p); givenBy.push([name, method]); const has = (e: ts.Node) => { const t = checker.getNonNullableType(checker.getTypeAtLocation(e)); return !!(t.flags & ts.TypeFlags.Any) || !!checker.getPropertyOfType(t, method); };
    // the parameter, and which part of it: `bank` of `{ bank }`, `o.bank` or `const { bank } = o`
    let d: ts.Node = first, part: string | undefined = undefined, param: ts.Node | undefined = undefined;
    for (let n = 0; n < 20 && !param; n++) {
      while (ts.isBindingElement(d) || ts.isBindingName(d)) { if (ts.isBindingElement(d)) part = d.dotDotDotToken ? undefined : (d.propertyName ?? d.name).getText(); d = d.parent; } if (ts.isParameter(d)) { param = d; break; }
      let e = ts.isVariableDeclaration(d) && d.initializer ? strip(d.initializer) : undefined; while (e && ts.isPropertyAccessExpression(e)) { part = e.name.text; e = strip(e.expression); } const of = e && symbolOf(e)?.declarations?.[0]; if (!of) break; d = of;
    }
    const ofWhole = (x: ts.Node, n: string): void => { const t = checker.getTypeAtLocation(x), m = t.symbol && isFile(t.symbol) ? checker.getPropertyOfType(t, n) : undefined, s = m && target(m), d = s?.declarations?.[0]; if (!s || !d || !ofProject.has(d.getSourceFile()) || sources.has(s)) return; sources.set(s, name); if (ts.isVariableDeclaration(d) && d.initializer) from(d.initializer); };
    const from = (x: ts.Node): void => { // everything in there that could be it, or gives it
      const e = strip(x); if (been.has(e)) return; been.add(e);
      const is = (s: ts.Symbol | undefined): void => { const t = s && target(s); if (t?.declarations?.some((x) => ofProject.has(x.getSourceFile())) && !isFile(t) && !sources.has(t)) sources.set(t, name); };
      if (ts.isIdentifier(e)) { const s = symbolOf(e), d = s?.declarations?.[0]; if (!s || !d || !ofProject.has(d.getSourceFile())) return; is(s); if (isFile(s)) { if (part) is(checker.getExportsOfModule(s).find((x) => x.name === part)); return; } let v: ts.Node = d; for (; ts.isBindingElement(v) || ts.isBindingName(v); v = v.parent) if (ts.isBindingElement(v)) { const k = v.propertyName ?? v.name; if (ts.isIdentifier(k)) ofWhole(v.parent, k.text); } // `const { bank } = await import('./things.js')`
        if (part) ofWhole(e, part); if (ts.isVariableDeclaration(v) && v.initializer) from(v.initializer); return; }
      if (ts.isPropertyAccessExpression(e)) { const s = symbolOf(e.name), d = s?.declarations?.[0]; if (d && (ts.isVariableDeclaration(d) || ts.isBindingElement(d) || ts.isFunctionDeclaration(d))) { const fresh = !sources.has(s!); is(s); if (fresh && ts.isVariableDeclaration(d) && d.initializer) from(d.initializer); } return from(e.expression); } if (ts.isElementAccessExpression(e)) return from(e.expression); if (ts.isAwaitExpression(e)) return from(e.expression);
      if (ts.isConditionalExpression(e)) { from(e.whenTrue); from(e.whenFalse); } else if (ts.isBinaryExpression(e)) { from(e.left); from(e.right); }
      else if (ts.isCallExpression(e)) { from(e.expression); for (const a of e.arguments) if (has(a)) from(a); } else if (ts.isNewExpression(e)) { for (const a of e.arguments ?? []) if (has(a)) from(a); }
      else if (ts.isObjectLiteralExpression(e)) for (const m of e.properties) { if (ts.isSpreadAssignment(m)) from(m.expression); else if (ts.isPropertyAssignment(m)) { if (has(m.initializer)) from(m.initializer); } else if (ts.isShorthandPropertyAssignment(m) && has(m.name)) from(m.name); }
    };
    for (const r of param ? usesOf(maker).refs : []) {
      const e = callee(r), c = e.parent; if (!ts.isCallExpression(c)) continue; const a = c.expression === e ? c.arguments[maker.parameters.indexOf(param as ts.ParameterDeclaration)] : c.arguments[0] === e ? c.arguments[1] : undefined; if (!a) continue;
      const o = strip(a), own = ts.isObjectLiteralExpression(o) && part ? o.properties.find((m) => m.name?.getText() === part) : undefined; from(own ? (ts.isPropertyAssignment(own) ? own.initializer : ts.isShorthandPropertyAssignment(own) ? own.name : a) : a);
    }
  }
  // "o.store.add", seeing through constants like `const add = o.store.add`
  function pathOf(n: ts.Node): string | undefined {
    const e = strip(n);
    if (ts.isIdentifier(e)) {
      const s = symbolOf(e), d = s?.declarations?.[0];
      if (roots.has(e.text)) return s === roots.get(e.text) ? e.text : undefined;
      if (!s || !d) return e.text;
      if (ts.isVariableDeclaration(d) && d.initializer && ts.isIdentifier(d.name) && isConst(d)) { const i = strip(d.initializer); if (ts.isPropertyAccessExpression(i)) { const p = pathOf(i); if (p && isGuardedPath(p)) return p; } }
      if (d.getSourceFile() === entryFile && ts.isBindingElement(d)) { // `{ store, bank }` as the entry's own parameter, or something else that is taken apart
        let of: ts.Node = d; while (ts.isBindingElement(of) || ts.isBindingName(of)) of = of.parent;
        return (ts.isParameter(of) ? of.parent === maker : of.parent?.parent?.parent === entryFile || (!!maker && of.parent?.parent?.parent === maker.body)) ? e.text : undefined;
      }
      const own = d.getSourceFile() === entryFile && !!maker && (ts.isParameter(d) ? d.parent === maker : !!d.parent?.parent?.parent && d.parent.parent.parent === maker.body);
      if (d.getSourceFile() === entryFile && ts.isParameter(d) && d.parent !== maker) return undefined;
      if (d.getSourceFile() === entryFile && ts.isVariableDeclaration(d) && !own && d.parent?.parent?.parent !== entryFile) return undefined;
      return e.text;
    }
    if (ts.isPropertyAccessExpression(e)) { const b = pathOf(e.expression); return b && `${b}.${e.name.text}`; }
    return undefined;
  }
  const isGuardedPath = (p: string) => p in config.paid || Object.keys(config.effects).some((x) => x === p || x.startsWith(p + '.'));

  // ---- which functions matter ----
  const fns = new Map<ts.Symbol, ts.FunctionLikeDeclaration>(), relevant = new Set<ts.Symbol>();
  const noteFn = (name: ts.Node | undefined, f: ts.Node | undefined) => { const s = name && symbolOf(name), g = f && strip(f); if (s && g && (ts.isFunctionDeclaration(g) || ts.isArrowFunction(g) || ts.isFunctionExpression(g))) fns.set(s, g); };
  for (const f of config.files) walk(source(f), (n) => { if (around && inside(handler, n)) return; if (ts.isFunctionDeclaration(n) && n !== entryFn) noteFn(n.name, n); if (ts.isVariableDeclaration(n) && n !== entryDecl && isConst(n)) noteFn(n.name, n.initializer); });
  for (const f of config.files) walk(source(f), (n) => { // JavaScript takes the function then, and TypeScript only says so in an error that nobody may have looked at
    if (!ts.isFunctionLike(n) || !('body' in n) || !n.body || !ts.isBlock(n.body as ts.Node)) return; const given = (b: ts.BindingName): string[] => (ts.isIdentifier(b) ? [b.text] : b.elements.flatMap((x) => (ts.isOmittedExpression(x) ? [] : given(x.name)))), names = n.parameters.flatMap((p) => given(p.name));
    for (const s of (n.body as ts.Block).statements) if (ts.isFunctionDeclaration(s) && s.name && names.includes(s.name.text)) stop(`\`${s.name.text}\` is a parameter and a function here`, s);
  });
  // the calls that matter in a piece of code
  function effectsIn(n: ts.Node): ts.Node[] {
    const r: ts.Node[] = [];
    walk(n, (x) => {
      if (ts.isCallExpression(x)) { const p = pathOf(x.expression); if (p && (p in config.effects || p in config.paid)) r.push(x); }
      if (ts.isIdentifier(x) && !isDeclName(x)) { const s = symbolOf(x); if (s && relevant.has(s)) r.push(x); }
    });
    return r;
  }
  const isDeclName = (x: ts.Identifier) => (ts.isFunctionDeclaration(x.parent) || ts.isVariableDeclaration(x.parent) || ts.isBindingElement(x.parent) || ts.isParameter(x.parent)) && x.parent.name === x;
  for (let size = -1; size !== relevant.size;) { size = relevant.size; for (const [s, f] of fns) if (f.body && effectsIn(f.body).length) relevant.add(s); }
  const matters = (n: ts.Node) => effectsIn(n).length > 0;

  // With a ready-made claim, the options are the variables that the entry gets or makes at its start, before there is any request: `limit` in
  // `make({ store, limit })`, `make(store, limit)` or `const limit = o.limit`. Each has one value for all requests. `o.limit` itself is none:
  // whoever made `o` can change it later.
  const ownOptions = new Map<string, { ty: string; s: ts.Symbol }>(), looking = new Set<ts.Symbol>(), atStart = (d: ts.Node) => !!maker && ts.isVariableDeclaration(d) && d.parent.parent.parent === maker.body;
  const fromEntry = (e: ts.Node): boolean => { const x = strip(e), d = ts.isIdentifier(x) ? symbolOf(x)?.declarations?.[0] : undefined; return ts.isPropertyAccessExpression(x) ? fromEntry(x.expression) : !!d && ts.isParameter(d) && d.parent === maker; };
  // Whether this has the type that the code says. `text as any as number` could be NaN, and so could something that is `any`.
  const fits = (n: ts.Node): boolean => {
    if (checker.getTypeAtLocation(n).flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) return false; if (ts.isPropertyAccessExpression(n)) return fits(n.expression);
    return strip(n) === n || (fits((n as ts.AsExpression).expression) && checker.isTypeAssignableTo(checker.getTypeAtLocation((n as ts.AsExpression).expression), checker.getTypeAtLocation(n)));
  };
  // Whether it is there by its type. In `limits: Record<string, number>` or `list: number[]`, `limits.day` or `const [first] = list` may be missing, and the type says number.
  const isNamed = (n: ts.Node): boolean => { const e = strip(n); return !ts.isPropertyAccessExpression(e) || !!checker.getPropertyOfType(checker.getTypeAtLocation(e.expression), e.name.text); };
  const isNamedPart = (d: ts.BindingElement): boolean => {
    const of = d.parent, name = d.propertyName ?? d.name; if (d.initializer) return true; if (d.dotDotDotToken) return false;
    const key = ts.isArrayBindingPattern(of) ? String(of.elements.indexOf(d)) : ts.isIdentifier(name) || ts.isStringLiteral(name) ? name.text : undefined; return key !== undefined && !!checker.getPropertyOfType(checker.getTypeAtLocation(of), key);
  };
  // Whether this is a parameter of the entry, or a part of one: `limit`, `o.limits.day`, or `limits.day` if `o` was taken apart in the parameters. Not if
  // the code gives it another value first, or a default that could be NaN.
  const isPart = (e: ts.Node): boolean => {
    const x = strip(e); if (ts.isPropertyAccessExpression(x)) { const f = checker.getSymbolAtLocation(x.name); return !(f && setFields.has(f)) && isPart(x.expression); }
    const s = ts.isIdentifier(x) ? symbolOf(x) : undefined, first = s?.declarations?.find(isVariable); let d: ts.Node | undefined = first; if (!s || !d || !constant(s)) return false; const defaults: ts.Expression[] = [];
    for (; ts.isBindingElement(d) || ts.isBindingName(d); d = d.parent) if (ts.isBindingElement(d) && d.initializer) defaults.push(d.initializer);
    if (!ts.isParameter(d) || d.parent !== maker || (ts.isBindingElement(first!) && SIMPLE_TYPES.has(typeAt(x)) && !isNamedPart(first))) return false; if (d.initializer) defaults.push(d.initializer);
    const known = (v: ts.Expression): boolean => { const o = strip(v); return ts.isObjectLiteralExpression(o) ? o.properties.every((q) => ts.isPropertyAssignment(q) && known(q.initializer)) : isGiven(v); }; return defaults.every(known);
  };
  // Whether this is made only of what the entry was given and of what is known. Anything else, such as `Number(text)`, could be NaN.
  const isGiven = (n: ts.Node, orElse = false): boolean => { // `orElse`: something else is taken if it is missing
    const e = strip(n), K = ts.SyntaxKind; if (!fits(n)) return false; if (isPart(e)) return isNamed(e) || orElse; try { exact(e, newEnv('', e)); return true; } catch (x) { if (!(x instanceof Inexact)) throw x; }
    return ts.isBinaryExpression(e) && [K.QuestionQuestionToken, K.BarBarToken, K.PlusToken, K.MinusToken, K.AsteriskToken].includes(e.operatorToken.kind) && isGiven(e.left, [K.QuestionQuestionToken, K.BarBarToken].includes(e.operatorToken.kind)) && isGiven(e.right);
  };
  const ownOption = (s: ts.Symbol): Term | undefined => {
    let d: ts.Node | undefined = s.declarations?.find(isVariable); if (!ready || !d || !constant(s)) return undefined; const parts: ts.Expression[] = [], part = ts.isBindingElement(d) ? d : undefined;
    while (ts.isBindingElement(d) || ts.isBindingName(d)) { if (ts.isBindingElement(d) && d.initializer) parts.push(d.initializer); d = d.parent; }
    if (ts.isParameter(d) && d.initializer) parts.push(d.initializer);
    const ty = typeName(checker.getTypeOfSymbol(s)), name = leanName(s.name); if (!SIMPLE_TYPES.has(ty) || (part && !isNamedPart(part))) return undefined;
    if (!ts.isParameter(d)) { // `looking`: one that is made of itself has no value
      if (!ts.isVariableDeclaration(d) || !atStart(d) || !d.initializer || looking.has(s)) return undefined;
      looking.add(s); try { if (![d.initializer, ...parts].every((x) => isGiven(x))) return undefined; } finally { looking.delete(s); }
    } else if (d.parent !== maker || (ty === 'Rat' && !parts.every((x) => isGiven(x)))) return undefined;
    const had = ownOptions.get(name); if (had && had.s !== s) stop(`two things are called ${name}`, d); ownOptions.set(name, { ty, s }); return T(`o.${name}`, ty, ['o']);
  };
  const optionFields = (): string => [...[...ownOptions].map(([x, { ty }]) => `\n  ${x} : ${ty}`), ...Object.entries(config.options).flatMap(([name, fields]) => { const p = entryFn.parameters.find((p) => p.name.getText() === name) ?? stop(`${theEntry} has no parameter ${name}`, entryFn);
    return fields.map((x) => { const s = checker.getPropertyOfType(checker.getTypeAtLocation(p), x), ty = s && typeName(checker.getTypeOfSymbol(s)); if (!ty || !SIMPLE_TYPES.has(ty)) return stop(`\`${name}.${x}\` isn't a number, a text, or yes or no`, p); return `\n  ${x} : ${ty}`; }); })].join('');
  // Lean has one value for an option, so nothing may change it: here, or through another name for the same object.
  const optionField = new Set(Object.entries(config.options).flatMap(([name, fields]) => { const p = entryFn.parameters.find((p) => p.name.getText() === name); return p ? fields.flatMap((x) => checker.getPropertyOfType(checker.getTypeAtLocation(p), x)?.declarations ?? []) : []; }));
  const isOption = (n: ts.Node): boolean => {
    if (!ts.isPropertyAccessExpression(n) && !ts.isElementAccessExpression(n)) return false;
    const p = inside(n, entryFn) ? pathOf(n) : undefined, s = checker.getSymbolAtLocation(ts.isPropertyAccessExpression(n) ? n.name : n.argumentExpression);
    return Object.entries(config.options).some(([name, fields]) => fields.some((x) => p === `${name}.${x}`)) || !!s?.declarations?.some((d) => optionField.has(d));
  };
  // ---- types ----
  const described = new Map<ts.Type, string>(); // the TypeScript types of what known calls give, filled below
  function typeName(t: ts.Type): string {
    const promised = settled(t); if (promised) return typeName(promised);
    if (t.aliasSymbol && t.aliasSymbol.name in config.types) return config.types[t.aliasSymbol.name];
    const known = described.get(t); if (known) return known;
    const f = t.flags;
    if (f & ts.TypeFlags.Unknown) return 'Err';
    if (f & (ts.TypeFlags.Void | ts.TypeFlags.Undefined)) return 'Unit';
    const parts = t.isUnion() ? t.types : [t], every = (g: number, l = parts) => l.length > 0 && l.every((p) => p.flags & g);
    if (every(ts.TypeFlags.StringLike)) return 'String';
    if (every(ts.TypeFlags.NumberLike)) return 'Rat';
    if (every(ts.TypeFlags.BooleanLike)) return 'Bool';
    if (every(ts.TypeFlags.NumberLike, parts.filter((p) => !(p.flags & ts.TypeFlags.Undefined)))) return 'Option Rat';
    const usage = receipt.field ? checker.getPropertyOfType(checker.getApparentType(t), receipt.field) : undefined;
    if (usage && parts.length === 1) { const u = checker.getTypeOfSymbol(usage); if (u.aliasSymbol && u.aliasSymbol.name in config.types) return 'Paid'; }
    return 'Val';
  }
  const typeAt = (n: ts.Node) => typeName(checker.getTypeAtLocation(n)), SIMPLE_TYPES = new Set(['Rat', 'String', 'Bool', 'Option Rat']);
  // An object that a known call gives has the type that the settings say, also where a function takes it or gives it back, and after a test
  // whether it is there. Not if two calls disagree.
  const gives: [ts.Type, string][] = [];
  for (const f of config.files) walk(source(f), (n) => { const k = ts.isCallExpression(n) ? config.known[pathOf(n.expression) ?? ''] : undefined, r = k && checker.getTypeAtLocation(n), t = r && (settled(r) ?? r); if (k && t && !(t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown))) for (const u of new Set([t, checker.getNonNullableType(t)])) if (typeName(u) === 'Val') gives.push([u, k.type]); });
  for (const [t, type] of gives) if (gives.every(([u, other]) => u !== t || other === type)) described.set(t, type);
  const promiseMaker = (n: ts.Node): string | undefined => { const c = checker.getTypeAtLocation(n).getCallSignatures()[0], p = c && settled(c.getReturnType()); return p ? typeName(p) : undefined; };

  // ---- can it throw, or wait? ----
  // Whether each kind of value that this can be is one of these.
  const only = (n: ts.Node, flags: ts.TypeFlags): boolean => { const t = checker.getTypeAtLocation(n), b = checker.getBaseConstraintOfType(t) ?? t; return (b.isUnion() ? b.types : [b]).every((x) => (x.isIntersection() ? x.types : [x]).some((y) => y.flags & flags)); };
  const NOTHING = ts.TypeFlags.Null | ts.TypeFlags.Undefined | ts.TypeFlags.Void, BIG = ts.TypeFlags.BigIntLike, SIMPLE = ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike | ts.TypeFlags.BooleanLike | NOTHING;
  // On numbers and texts an operator can't throw. On an object it runs code of that object. On bigints, `/` and `%` throw for zero, and `**` and
  // shifts if the result is too large or the power is negative.
  function operatorThrows(op: ts.SyntaxKind, left: ts.Expression, right: ts.Expression): boolean {
    const K = ts.SyntaxKind, both = (f: ts.TypeFlags) => only(left, f) && only(right, f), text = right.getText().replace(/_/g, '');
    switch (op) {
      case K.EqualsEqualsEqualsToken: case K.ExclamationEqualsEqualsToken: case K.CommaToken: case K.BarBarToken: case K.AmpersandAmpersandToken: case K.QuestionQuestionToken:
      case K.BarBarEqualsToken: case K.AmpersandAmpersandEqualsToken: case K.QuestionQuestionEqualsToken: return false;
      case K.EqualsToken: return !ts.isIdentifier(left) && !ts.isPropertyAccessExpression(left); // taking an object apart can throw
      case K.EqualsEqualsToken: case K.ExclamationEqualsToken: return !both(SIMPLE | BIG) && !only(left, NOTHING) && !only(right, NOTHING);
      case K.LessThanToken: case K.LessThanEqualsToken: case K.GreaterThanToken: case K.GreaterThanEqualsToken: return !both(SIMPLE | BIG);
      case K.PlusToken: case K.PlusEqualsToken: return !both(SIMPLE) && !both(BIG) && !(both(SIMPLE | BIG) && (only(left, ts.TypeFlags.StringLike) || only(right, ts.TypeFlags.StringLike)));
      case K.MinusToken: case K.MinusEqualsToken: case K.AsteriskToken: case K.AsteriskEqualsToken: case K.AmpersandToken: case K.AmpersandEqualsToken: case K.BarToken: case K.BarEqualsToken: case K.CaretToken: case K.CaretEqualsToken: return !both(SIMPLE) && !both(BIG);
      case K.SlashToken: case K.SlashEqualsToken: case K.PercentToken: case K.PercentEqualsToken: return !both(SIMPLE) && !(both(BIG) && /^[1-9]\d*n$/.test(text));
      case K.AsteriskAsteriskToken: case K.AsteriskAsteriskEqualsToken: case K.LessThanLessThanToken: case K.LessThanLessThanEqualsToken: case K.GreaterThanGreaterThanToken: case K.GreaterThanGreaterThanEqualsToken: return !both(SIMPLE) && !(both(BIG) && /^\d{1,3}n$/.test(text));
      case K.GreaterThanGreaterThanGreaterThanToken: case K.GreaterThanGreaterThanGreaterThanEqualsToken: return !both(SIMPLE);
      default: return true; // `in` and `instanceof`
    }
  }
  // Whether this can be null or undefined when the code runs. `!` and `as` only say something to the compiler, so what stands before them counts too.
  const maybeNothing = (n: ts.Node): boolean => { const t = checker.getTypeAtLocation(n); return !!(t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) || checker.getNonNullableType(t) !== t || (strip(n) !== n && maybeNothing((n as ts.AsExpression).expression)); };
  const getter = (t: ts.Type, name: string) => !!((checker.getPropertyOfType(checker.getApparentType(t), name)?.flags ?? 0) & ts.SymbolFlags.Accessor);
  // Whether taking `from` apart like this can throw: there is nothing, a default or a getter throws, or it is no list.
  function apartThrows(p: ts.BindingName, from: ts.Node): boolean {
    if (ts.isIdentifier(p)) return false;
    const t = checker.getTypeAtLocation(from);
    return maybeNothing(from) || (ts.isArrayBindingPattern(p) && !checker.isArrayType(t) && !checker.isTupleType(t)) || p.elements.some((x) => !ts.isOmittedExpression(x)
      && ((!!x.initializer && canThrow(x.initializer)) || (!!x.propertyName && ts.isComputedPropertyName(x.propertyName)) || (ts.isObjectBindingPattern(p) && getter(t, (x.propertyName ?? x.name).getText())) || !ts.isIdentifier(x.name)));
  }
  function canThrow(n: ts.Node): boolean {
    if (ts.isTypeNode(n) || ts.isFunctionLike(n)) return false;
    if (ts.isCallExpression(n)) return !config.quiet.includes(pathOf(n.expression) ?? '') || n.arguments.some(canThrow);
    if (ts.isPropertyAccessExpression(n)) return (!n.questionDotToken && maybeNothing(n.expression)) || getter(checker.getTypeAtLocation(n.expression), n.name.text) || canThrow(n.expression);
    const fine = ts.isIdentifier(n) || ts.isLiteralExpression(n) || ts.isToken(n) || ts.isParenthesizedExpression(n) || ts.isObjectLiteralExpression(n) || ts.isPropertyAssignment(n) || ts.isShorthandPropertyAssignment(n) || ts.isSpreadAssignment(n)
      || ts.isConditionalExpression(n) || ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.ExclamationToken || only(n.operand, SIMPLE) || (n.operator !== ts.SyntaxKind.PlusToken && only(n.operand, BIG)))) || ts.isExpressionStatement(n) || ts.isIfStatement(n) || ts.isBlock(n) || ts.isVariableStatement(n) || ts.isVariableDeclarationList(n) || ts.isVariableDeclaration(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n)
      || (ts.isBinaryExpression(n) && !operatorThrows(n.operatorToken.kind, n.left, n.right));
    if (!fine) return true;
    let r = false; ts.forEachChild(n, (c) => { r ||= canThrow(c); }); return r;
  }
  const waits = (n: ts.Node) => own(n, (x) => ts.isAwaitExpression(x) || (ts.isForOfStatement(x) && !!x.awaitModifier));
  const returns = (n: ts.Node) => own(n, ts.isReturnStatement);
  // Whether a `break` or `continue` in it goes on somewhere outside of it. With a label it could always.
  const jumps = (n: ts.Node, only = ts.isBreakOrContinueStatement, loop = false, choice = false): boolean => {
    if (ts.isBreakOrContinueStatement(n)) return only(n) && (!!n.label || !(loop || (choice && ts.isBreakStatement(n))));
    return !ts.isFunctionLike(n) && !!ts.forEachChild(n, (c) => jumps(c, only, loop || ts.isIterationStatement(n, false), choice || ts.isSwitchStatement(n)));
  };
  const leaves = (s: ts.Statement | undefined): boolean => !!s && (ts.isReturnStatement(s) || ts.isThrowStatement(s) || ts.isBreakOrContinueStatement(s) || (ts.isBlock(s) && s.statements.some(leaves)) || (ts.isIfStatement(s) && leaves(s.thenStatement) && leaves(s.elseStatement)));

  // ---- writing Lean ----
  let fresh = 0; const defs: string[] = [], made = new Map<ts.Symbol, Fn>(), pures = new Map<ts.Symbol, Pure>(), consts = new Map<string, Term>(), busy = new Set<ts.Symbol>();
  type Pure = { name: string; params: Param[]; ret: string; tests: boolean; o: boolean }; // `o`: it uses an option
  // `real`: the numbers that can't be NaN here. `gives.nan`: this function could give back NaN.
  type Env = { vars: Map<ts.Symbol, Term>; tainted: Set<ts.Symbol>; real: Set<string>; gives: { nan: boolean }; ret: string; at: ts.Node };
  const newEnv = (ret: string, at: ts.Node): Env => ({ vars: new Map(), tainted: new Set(), real: new Set(), gives: { nan: false }, ret, at });
  // the last ones are what `show` writes, with the names of `Core.lean`
  const RESERVED = new Set([...WORDS, 'all', 'o', 'P', 'Val', 'Err', 'Paid', 'Options', 'request', 'Prog', 'Res', 'Flow', 'bind', 'catch_', 'tick', 'join', 'awaitAny', 'anyOf', 'run', 'forkN', 'seq', 'orElse', 'times', 'loop', ...(ready ? ['now', 'later', ...Object.keys(ready.calls)] : [])]);
  const ownFiles = program.getSourceFiles().filter((f) => !program.isSourceFileDefaultLibrary(f)), leanName = (n: string) => (RESERVED.has(n) || /[^A-Za-z0-9_.]/.test(n) ? n.replace(/[^A-Za-z0-9_.]/g, '_') + '_' : n), above = new Set(topNames(ownFiles).map(leanName));
  const nameFor = (text: string, env: Env): string => { const t = config.reserved?.includes(text) ? text + '_' : leanName(text), used = new Set([...env.vars.values()].map((v) => v.s)); let r = t; for (let i = 2; used.has(r) || above.has(r); i++) r = `${t}${i}`; return r; };
  const temp = () => `v${small(++fresh)}`, temps = new Map<string, string>(), T = (s: string, ty: string, vars: string[] = []): Term => { if (vars.length === 1 && vars[0] === s && /^v[₀-₉]+$/.test(s)) temps.set(s, ty); return { s, ty, vars }; };
  const other = (n: ts.Node, ty: string): IR => ({ k: 'other', ty, throws: canThrow(n), waits: waits(n), note: '' });
  // what the Lean text doesn't use is still worked out: it can throw, or wait
  const FAILS: Bind = { x: '_', p: { k: 'other', ty: 'Unit', throws: true, waits: false, note: '' } }; // or not
  const aside = (n: ts.Node): Bind[] => (!ts.isFunctionLike(n) && (canThrow(n) || waits(n)) ? [{ x: '_', p: other(n, 'Unit') }] : []);
  const bindAll = (b: Bind[], rest: IR): IR => b.reduceRight<IR>((r, x) => ('p' in x ? { k: 'bind', x: x.x, p: x.p, rest: r } : { k: 'let', x: x.x, t: x.t, rest: r }), rest);
  const copy = (env: Env, real: string[] = []): Env => ({ ...env, vars: new Map(env.vars), tainted: new Set(env.tainted), real: new Set([...env.real, ...real]) });

  // ---- NaN ----
  // A number in Lean is never NaN, and a `number` can be. So with a ready-made claim, one that comes from somewhere else could be NaN until the
  // code has looked. Until then it can't be told to a call that matters, and a test on it can also go the way that it goes for NaN. `===`, `<` and
  // so on are false for NaN whatever stands on the other side, and `!==` is true. With a page of your own about the calls, that page has to say it.
  const numeric = (ty: string) => ty === 'Rat' || ty === 'Option Rat';
  const couldBeNaN = (t: Term, env: Env): boolean => !!ready && numeric(t.ty) && t.vars.some((x) => x !== 'o' && !env.real.has(x) && numeric([...env.vars.values()].find((v) => v.s === x)?.ty ?? temps.get(x) ?? 'Rat'));
  const NAN = 'this number could be NaN, and the claim says nothing about NaN: look before, for example with `if (!(n > 0)) return`, and keep it in a `const`';
  // the names in `e` that can't be NaN if `e` isn't
  function namesIn(node: ts.Node, env: Env): string[] {
    const e = strip(node), K = ts.SyntaxKind;
    if (ts.isIdentifier(e)) { const s = symbolOf(e), v = constant(s) ? env.vars.get(s) : undefined; return v && numeric(v.ty) ? v.vars : []; }
    if (ts.isPrefixUnaryExpression(e) && e.operator === K.MinusToken) return namesIn(e.operand, env);
    if (ts.isBinaryExpression(e) && [K.PlusToken, K.MinusToken, K.AsteriskToken].includes(e.operatorToken.kind)) return [...namesIn(e.left, env), ...namesIn(e.right, env)];
    return ts.isBinaryExpression(e) && e.operatorToken.kind === K.QuestionQuestionToken ? namesIn(e.left, env) : [];
  }
  // whether something in it could be NaN and has a name, so that a test on it says something about it
  const asksNaN = (n: ts.Node, env: Env) => !!ready && own(n, (x) => { const v = ts.isIdentifier(x) ? env.vars.get(symbolOf(x)!) : undefined; return !!v && couldBeNaN(v, env); });
  const fromLibrary = (n: ts.Node) => { const d = symbolOf(n)?.declarations; return !!d?.length && d.every((x) => program.isSourceFileDefaultLibrary(x.getSourceFile())); };
  // Whether a number that isn't followed can't be NaN: `list.length`, `Date.now()`, `Number(text) || 0`
  function isReal(node: ts.Node, env: Env): boolean {
    const e = strip(node), K = ts.SyntaxKind, all = (...l: ts.Node[]) => l.every((x) => isReal(x, env)); if (!only(e, ts.TypeFlags.NumberLike)) return false;
    try { return !couldBeNaN(exact(e, env), env); } catch (x) { if (!(x instanceof Inexact)) throw x; }
    if (ts.isPropertyAccessExpression(e)) return ['length', 'size'].includes(e.name.text) && fromLibrary(e.name);
    if (ts.isPrefixUnaryExpression(e)) return e.operator === K.TildeToken || ((e.operator === K.MinusToken || e.operator === K.PlusToken) && all(e.operand));
    if (ts.isConditionalExpression(e)) return all(e.whenTrue, e.whenFalse);
    if (ts.isCallExpression(e)) { const p = e.expression.getText(); return ts.isPropertyAccessExpression(e.expression) && fromLibrary(e.expression.expression) && (p === 'Date.now' || (/^Math\.(floor|ceil|round|trunc|abs|sign|min|max)$/.test(p) && all(...e.arguments))); }
    if (!ts.isBinaryExpression(e)) return false;
    switch (e.operatorToken.kind) {
      case K.PlusToken: case K.MinusToken: case K.AsteriskToken: case K.QuestionQuestionToken: return all(e.left, e.right);
      case K.SlashToken: case K.PercentToken: return all(e.left) && ts.isNumericLiteral(strip(e.right)) && Number((strip(e.right) as ts.NumericLiteral).text) !== 0;
      case K.BarBarToken: return all(e.right); // NaN counts as false
      case K.AmpersandToken: case K.BarToken: case K.CaretToken: case K.LessThanLessThanToken: case K.GreaterThanGreaterThanToken: case K.GreaterThanGreaterThanGreaterThanToken: return true;
      default: return false;
    }
  }
  const not = (t: Term): Term => ({ ...T(`(¬ ${t.s})`, 'Prop', t.vars), yes: t.no, no: t.yes });
  const either = (or: boolean, a: Term, b: Term, t: Term): Term => {
    const all = (x: string[] = [], y: string[] = []) => [...x, ...y], both = (x: string[] = [], y: string[] = []) => x.filter((n) => y.includes(n));
    return { ...t, yes: (or ? both : all)(a.yes, b.yes), no: (or ? all : both)(a.no, b.no) };
  };
  // A test on a number that could be NaN. For NaN it is `whenNaN`, whatever else there is, so if it isn't, these names are no NaN.
  const maybe = (b: Bind[], t: Term, whenNaN: boolean, names: string[]): { b: Bind[]; t: Term } => { const x = temp(); return { b: [...b, { x, p: { k: 'other', ty: 'Bool', throws: false, waits: false, note: '' } }], t: { ...T(`(${t.s} ${whenNaN ? '∨' : '∧'} ${x} = true)`, 'Prop', [...t.vars, x]), [whenNaN ? 'no' : 'yes']: names } }; };
  // `Number.isFinite(n)` and so on: what they say about NaN. The answer itself isn't followed.
  function asksNumber(e: ts.Node, env: Env): { b: Bind[]; t: Term } | undefined {
    if (!ready || !ts.isCallExpression(e) || e.arguments.length !== 1) return undefined;
    const m = /^(?:Number\.)?(?:(isNaN)|isFinite)$|^Number\.is(?:Safe)?Integer$/.exec(e.expression.getText()), f = e.expression; if (!m || !fromLibrary(ts.isPropertyAccessExpression(f) ? f.expression : f)) return undefined;
    const x = temp(), a = e.arguments[0]; return { b: [...aside(a), { x, p: { k: 'other', ty: 'Bool', throws: false, waits: false, note: '' } }], t: { ...T(`(${x} = true)`, 'Prop', [x]), [m[1] ? 'no' : 'yes']: namesIn(a, env) } };
  }

  const LOGIC = new Set([ts.SyntaxKind.BarBarToken, ts.SyntaxKind.AmpersandAmpersandToken, ts.SyntaxKind.LessThanToken, ts.SyntaxKind.LessThanEqualsToken, ts.SyntaxKind.GreaterThanToken, ts.SyntaxKind.GreaterThanEqualsToken, ts.SyntaxKind.EqualsEqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsEqualsToken]);
  // An expression the tool understands completely. Throws Inexact when it doesn't.
  function exact(node: ts.Node, env: Env, want?: string): Term {
    const e = node, no = (): never => { throw new Inexact(e.getText().slice(0, 80)); };
    if (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e) || ts.isSatisfiesExpression(e)) return exact(e.expression, env, want);
    if (ts.isAsExpression(e)) { const t = exact(e.expression, env, want); return t.ty === 'Err' || t.ty === typeAt(e) ? t : no(); }
    if (ts.isNumericLiteral(e)) { const t = e.getText().replace(/_/g, ''); return /^[\d.]+(e\d+)?$/i.test(t) ? wrap(T(`(${t.startsWith('.') ? '0' + t : t} : Rat)`, 'Rat'), want) : no(); }
    if (ts.isStringLiteral(e)) return T(JSON.stringify(e.text), 'String');
    if (e.kind === ts.SyntaxKind.TrueKeyword) return T('true', 'Bool');
    if (e.kind === ts.SyntaxKind.FalseKeyword) return T('false', 'Bool');
    if (ts.isIdentifier(e)) {
      if (e.text === 'undefined') return T(want?.startsWith('Option') ? 'none' : 'Val.undefined', want ?? 'Val');
      const s = symbolOf(e); if (!s || !constant(s)) return no();
      const v = env.vars.get(s) ?? ownOption(s); if (v?.onlyIf && typeAt(e) !== v.ty) return no(); if (v) return wrap(v, want);
      const d = s.declarations![0];
      if (ts.isVariableDeclaration(d) && ts.isSourceFile(d.parent.parent.parent) && d.initializer && !fns.has(s) && !ts.isObjectLiteralExpression(d.initializer)) return wrap(moduleConst(e.text, d.initializer), want);
      return no();
    }
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken) { const t = exact(e.operand, env); return t.ty === 'Rat' ? T(`(-${t.s})`, 'Rat', t.vars) : no(); }
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return bool(exactTest(e, env));
    if (ts.isPropertyAccessExpression(e)) {
      if (ts.isIdentifier(e.expression)) {
        const list = config.options[e.expression.text]; if (list && pathOf(e.expression) === e.expression.text) return list.includes(e.name.text) ? T(`o.${e.name.text}`, typeAt(e), ['o']) : no();
        const s = symbolOf(e.expression), d = s?.declarations?.[0];
        if (constant(s) && d && ts.isVariableDeclaration(d) && ts.isSourceFile(d.parent.parent.parent) && d.initializer && ts.isObjectLiteralExpression(d.initializer)) {
          read(d.initializer); const p = d.initializer.properties.find((x): x is ts.PropertyAssignment => ts.isPropertyAssignment(x) && x.name.getText() === e.name.text); if (!p || ts.isFunctionLike(strip(p.initializer))) return no();
          return wrap(moduleConst(`${e.expression.text}.${e.name.text}`, p.initializer), want);
        }
      }
      if (canThrow(e)) return no();
      const b = exact(e.expression, env);
      if (b.ty === 'Err' && e.name.text === 'status') return T(`${b.s}.status`, 'Option Rat', b.vars);
      if (b.ty === 'Paid' && e.name.text === receipt.field) return T(`${b.s}.${receipt.field}`, receipt.type, b.vars);
      if (receipt.type && b.ty === receipt.type) return T(`${b.s}.${e.name.text}`, typeAt(e), b.vars);
      const k = Object.values(config.known).find((k) => k.type === b.ty); if (k && e.name.text in k.fields) return fieldOf(b, e.name.text, k.fields[e.name.text], !!e.questionDotToken) ?? no();
      return no();
    }
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind, sign = ({ [ts.SyntaxKind.PlusToken]: '+', [ts.SyntaxKind.MinusToken]: '-', [ts.SyntaxKind.AsteriskToken]: '*' } as Record<number, string>)[op];
      if (sign) { const a = exact(e.left, env), b = exact(e.right, env); return a.ty === 'Rat' && b.ty === 'Rat' ? T(`(${a.s} ${sign} ${b.s})`, 'Rat', [...a.vars, ...b.vars]) : no(); }
      if (op === ts.SyntaxKind.QuestionQuestionToken) { const a = exact(e.left, env), b = exact(e.right, env, 'Rat'); return a.ty === 'Option Rat' && b.ty === 'Rat' ? T(`(${a.s}.getD ${b.s})`, 'Rat', [...a.vars, ...b.vars]) : no(); }
      return typeAt(e) === 'Bool' && LOGIC.has(op) ? bool(exactTest(e, env)) : no();
    }
    if (ts.isConditionalExpression(e)) {
      const c = strip(e.condition); // typeof s === 'number' ? s : 0
      if (ts.isBinaryExpression(c) && c.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken && ts.isTypeOfExpression(c.left) && ts.isStringLiteral(c.right) && c.right.text === 'number' && c.left.expression.getText() === strip(e.whenTrue).getText()) {
        const s = exact(c.left.expression, env), z = exact(e.whenFalse, env); return s.ty === 'Option Rat' && z.ty === 'Rat' ? T(`(${s.s}.getD ${z.s})`, 'Rat', [...s.vars, ...z.vars]) : no();
      }
      const t = exactTest(c, env), a = exact(e.whenTrue, env, want), b = exact(e.whenFalse, env, want); return a.ty === b.ty ? T(`(if ${t.s} then ${a.s} else ${b.s})`, a.ty, [...t.vars, ...a.vars, ...b.vars]) : no();
    }
    if (ts.isObjectLiteralExpression(e) && receipt.type && (want === receipt.type || (e.properties.length > 0 && config.types[checker.getContextualType(e)?.aliasSymbol?.name ?? ''] === receipt.type))) {
      const parts = e.properties.map((p) => { if (!ts.isShorthandPropertyAssignment(p) && !ts.isPropertyAssignment(p)) return no(); const optional = receipt.optional.includes(p.name.getText()), v = exact(ts.isPropertyAssignment(p) ? p.initializer : p.name, env, optional ? 'Option Rat' : 'Rat'); return { s: `${p.name.getText()} := ${v.s}`, vars: v.vars }; });
      return T(`{ ${parts.map((p) => p.s).join(', ')} }`, receipt.type, parts.flatMap((p) => p.vars));
    }
    if (ts.isCallExpression(e)) {
      const p = pathOf(e.expression); if (p === 'Math.ceil' && e.arguments.length === 1) { const a = exact(e.arguments[0], env); return a.ty === 'Rat' ? T(`((${a.s}).ceil : Rat)`, 'Rat', a.vars) : no(); }
      const f = pureFn(e.expression); if (!f || e.arguments.length > f.params.length) return no();
      const args = f.params.map((q) => { const a = e.arguments[q.index]; if (!a) return q.dflt ? T(q.dflt, q.ty, /\bo\./.test(q.dflt) ? ['o'] : []) : no(); const t = exact(a, env, q.ty); return t.ty === q.ty ? t : no(); });
      if (f.tests && args.some((a) => couldBeNaN(a, env))) throw new Unsure(e.getText());
      return wrap(T(`(${[f.name, ...(f.o ? ['o'] : []), ...args.map((a) => a.s)].join(' ')})`, f.ret, [...(f.o ? ['o'] : []), ...args.flatMap((a) => a.vars)]), want);
    }
    return no();
  }
  const wrap = (t: Term, want?: string): Term => (want === 'Option Rat' && t.ty === 'Rat' ? T(`(some ${t.s})`, want, t.vars) : t);
  const bool = (t: Term): Term => ({ ...T(/^\(([^\s()]+) = true\)$/.exec(t.s)?.[1] ?? `(decide ${t.s})`, 'Bool', t.vars), yes: t.yes, no: t.no });
  // `node` is what stands in TypeScript. In something that can be missing, an empty text, 0 and `false` count as false too, and an object never does.
  const EMPTY: Record<string, string> = Object.assign(Object.create(null), { Rat: '0', String: '""', Bool: 'false' }), inOption = (ty: string) => (ty.startsWith('Option ') ? ty.slice(7) : undefined);
  const truthy = (t: Term, node: ts.Node): Term => {
    const part = inOption(t.ty), s = part && part in EMPTY ? `(${t.s}.getD ${EMPTY[part]} ≠ ${EMPTY[part]})` : part && only(node, ts.TypeFlags.Object | ts.TypeFlags.NonPrimitive | NOTHING) ? `(${t.s}.isSome = true)`
      : ({ Bool: `(${t.s} = true)`, String: `(${t.s} ≠ "")`, Rat: `(${t.s} ≠ 0)`, Val: `(${t.s}.truthy = true)` } as Record<string, string>)[t.ty];
    if (!s) throw new Inexact(t.s); return { ...T(s, 'Prop', t.vars), yes: t.yes, no: t.no };
  };
  // A field of what a known call gives. If that can be missing, `x?.n` can be too. With `x.n` it is there, or the code throws, which stands before this.
  const fieldOf = (t: Term, name: string, ty: string, maybe: boolean): Term | undefined => (!inOption(t.ty) ? T(`${t.s}.${name}`, ty, t.vars) : !(ty in EMPTY) ? undefined
    : maybe ? T(`(${t.s}.map (·.${name}))`, `Option ${ty}`, t.vars) : T(`((${t.s}.map (·.${name})).getD ${EMPTY[ty]})`, ty, t.vars));
  // `x === null`, `x != undefined` and so on: what is looked at, and whether it has to be missing. `none` in Lean is both null and undefined, so
  // `===` has to name the one that `x` can be.
  function missing(e: ts.BinaryExpression): { x: ts.Expression; yes: boolean } | undefined {
    const K = ts.SyntaxKind, op = e.operatorToken.kind, strict = op === K.EqualsEqualsEqualsToken || op === K.ExclamationEqualsEqualsToken; if (!strict && op !== K.EqualsEqualsToken && op !== K.ExclamationEqualsToken) return undefined;
    const kind = (n: ts.Node) => (n.kind === K.NullKeyword ? ts.TypeFlags.Null : ts.isIdentifier(n) && n.text === 'undefined' ? ts.TypeFlags.Undefined : 0), right = kind(strip(e.right)), which = right || kind(strip(e.left)), x = right ? e.left : e.right; if (!which) return undefined;
    const t = checker.getTypeAtLocation(strip(x)), parts = t.isUnion() ? t.types : [t], can = (f: ts.TypeFlags) => parts.some((p) => p.flags & f);
    if (strict && (!can(which) || can(NOTHING & ~which))) return undefined;
    return { x, yes: op === K.EqualsEqualsEqualsToken || op === K.EqualsEqualsToken };
  }
  const isMissing = (t: Term, yes: boolean): Term | undefined => (inOption(t.ty) ? T(`(${t.s}.${yes ? 'isNone' : 'isSome'} = true)`, 'Prop', t.vars) : undefined);
  function exactTest(node: ts.Node, env: Env): Term {
    const e = strip(node);
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return not(exactTest(e.operand, env));
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind, K = ts.SyntaxKind;
      if (op === K.BarBarToken || op === K.AmpersandAmpersandToken) { const or = op === K.BarBarToken, a = exactTest(e.left, env), b = exactTest(e.right, copy(env, or ? a.no : a.yes)); return either(or, a, b, T(`(${a.s} ${or ? '∨' : '∧'} ${b.s})`, 'Prop', [...a.vars, ...b.vars])); }
      const cmp = ({ [K.LessThanToken]: '<', [K.LessThanEqualsToken]: '≤', [K.GreaterThanToken]: '>', [K.GreaterThanEqualsToken]: '≥', [K.EqualsEqualsEqualsToken]: '=', [K.ExclamationEqualsEqualsToken]: '≠' } as Record<number, string>)[op];
      const gone = missing(e), r = gone && isMissing(exact(gone.x, env), gone.yes); if (r) return r;
      if (cmp) { const a = exact(e.left, env), b = exact(e.right, env), order = !['=', '≠'].includes(cmp); if (a.ty !== b.ty || !(order ? ['Rat'] : ['Rat', 'String', 'Bool']).includes(a.ty)) throw new Inexact(e.getText()); if (couldBeNaN(a, env) || couldBeNaN(b, env)) throw new Unsure(e.getText()); return T(`(${a.s} ${cmp} ${b.s})`, 'Prop', [...a.vars, ...b.vars]); }
    }
    const t = exact(e, env); if (couldBeNaN(t, env)) throw new Unsure(e.getText()); return truthy(t, e);
  }
  // Each thing that is written out has a name of its own: two of them with the same name could be taken for each other.
  const written = new Map<string, ts.Node>(), claim = (name: string, n: ts.Node): string => { const had = written.get(name); if (had && had !== n) stop(`two things are called ${name}: here and at ${where(had)}`, n); written.set(name, n); return name; };
  // The objects at the top whose fields are used. Each field has to be there once, and nothing may change it.
  const objects = new Map<ts.Symbol, ts.Node>(), read = (o: ts.Node): void => {
    if (!ts.isObjectLiteralExpression(o) || !ts.isVariableDeclaration(o.parent) || objects.has(symbolOf(o.parent.name)!)) return;
    const names = o.properties.map((x) => x.name?.getText() ?? stop('an object from another one is outside the subset', x)); if (new Set(names).size !== names.length) stop('a field is there twice', o); objects.set(symbolOf(o.parent.name)!, o);
  };
  function moduleConst(text: string, init: ts.Expression): Term {
    const name = claim(leanName(text), init), had = consts.get(name); if (had) return had;
    const t = exact(init, newEnv('', init)), r = T(name, t.ty);
    defs.push(`/-- ${where(init)} -/\ndef ${name} : ${t.ty} := ${t.s}`); consts.set(name, r); return r;
  }
  // a function that only works something out
  function pureFn(callee: ts.Expression): Pure | undefined {
    const c = strip(callee); let s = symbolOf(ts.isPropertyAccessExpression(c) ? c.name : c), f: ts.Node | undefined = s && fns.get(s), name = c.getText();
    if (!f && s && ts.isPropertyAccessExpression(c) && ts.isIdentifier(c.expression)) { const d = s.declarations?.[0]; if (constant(symbolOf(c.expression)) && d && ts.isPropertyAssignment(d) && config.files.some((x) => source(x) === d.getSourceFile())) f = strip(d.initializer); }
    if (!s || !f || relevant.has(s) || !(ts.isFunctionDeclaration(f) || ts.isArrowFunction(f)) || !f.body) return undefined;
    const had = pures.get(s); if (had) return had;
    if (busy.has(s)) throw new Inexact('calls itself'); busy.add(s);
    try {
      const env = newEnv('', f); // a call with something that could be NaN is only followed if there is no test in it
      const params = f.parameters.map((p, index): Param => { if (!ts.isIdentifier(p.name) || p.dotDotDotToken) throw new Inexact('parameter'); const x = nameFor(p.name.text, env), ty = p.initializer ? 'Rat' : typeAt(p); env.real.add(x); env.vars.set(symbolOf(p.name)!, T(x, ty, [x])); return { x, ty, index, dflt: p.initializer && exact(p.initializer, env).s }; });
      let body: string, ret: string, o = false;
      if (ts.isBlock(f.body)) {
        const lines: string[] = [], last = f.body.statements.at(-1);
        for (const st of f.body.statements.slice(0, -1)) { if (!ts.isVariableStatement(st)) throw new Inexact('statement'); for (const d of st.declarationList.declarations) { if (!ts.isIdentifier(d.name) || !d.initializer || !isConst(d)) throw new Inexact('declaration'); const t = exact(d.initializer, env), x = nameFor(d.name.text, env); o ||= t.vars.includes('o'); env.real.add(x); env.vars.set(symbolOf(d.name)!, T(x, t.ty, [x])); lines.push(`let ${x} := ${t.s}`); } }
        if (!last || !ts.isReturnStatement(last) || !last.expression) throw new Inexact('no return');
        const t = exact(last.expression, env); lines.push(t.s); body = lines.join('\n  '); ret = t.ty; o ||= t.vars.includes('o');
      } else { const t = exact(f.body, env); body = t.s; ret = t.ty; o = t.vars.includes('o'); }
      const r = { name: claim(leanName(name), f), params, ret, o, tests: own(f.body, (x) => ts.isConditionalExpression(x) || ts.isCallExpression(x) || (ts.isPrefixUnaryExpression(x) && x.operator === ts.SyntaxKind.ExclamationToken) || (ts.isBinaryExpression(x) && LOGIC.has(x.operatorToken.kind))) }; defs.push(`/-- ${where(f)} -/\ndef ${r.name} ${[...(o ? ['(o : Options)'] : []), ...params.map((p) => `(${p.x} : ${p.ty})`)].join(' ')} : ${ret} :=\n  ${body}`); pures.set(s, r); return r;
    } finally { busy.delete(s); }
  }

  // `pick(…)` or `await pick(…)`, where the Lean side says what comes out. `given`: the promise goes to whoever called this function, who waits for it.
  function knownCall(node: ts.Expression, env: Env, given = false): { b: Bind[]; t: Term } | undefined {
    const c = strip(node), awaited = ts.isAwaitExpression(c), e = awaited ? strip(c.expression) : c, k = ts.isCallExpression(e) ? config.known[pathOf(e.expression) ?? ''] : undefined;
    if (!k || !ts.isCallExpression(e)) return undefined;
    const promise = maybePromise(e); if (promise && !awaited && !given) return undefined; // a promise that isn't looked at yet
    if (k.args && e.arguments.some(ts.isSpreadElement)) stop('spread arguments are outside the subset', e);
    if (k.args?.some((i) => i >= e.arguments.length)) stop('the settings want an argument that is missing here', e);
    const b: Bind[] = [], args: Term[] = [], x = temp();
    e.arguments.forEach((a, i) => { if (!k.args?.includes(i)) { b.push(...aside(a)); return; } const v = value(a, env); b.push(...v.b); args.push(v.t); });
    return { b: [...b, { x, p: { k: 'call', s: [k.lean, ...args.map((a) => a.s)].join(' '), ty: k.type, vars: args.flatMap((a) => a.vars), join: awaited || promise } }], t: T(x, k.type, [x]) };
  }
  // A `const` that could be anything, such as `order` from `req.body`, until the code looks: `if (typeof order !== 'string') return`. Where TypeScript
  // then knows that it is a text or a number, it is the same one each time. This says which of them, or nothing if it is never known or not always the same.
  const laterKnown = (d: ts.Identifier): string | undefined => {
    if (!ready || !constant(symbolOf(d)) || !(checker.getTypeAtLocation(d).flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown))) return undefined; const seen = new Set<string>();
    walk(entryFile, (n) => { if (ts.isIdentifier(n) && n !== d && n.text === d.text && symbolOf(n) === symbolOf(d)) { const ty = typeAt(n); if (ty === 'String' || ty === 'Rat') seen.add(ty); } }); return seen.size === 1 ? [...seen][0] : undefined;
  };
  // An expression, with whatever has to happen first. What isn't understood and doesn't matter becomes any value.
  function value(node: ts.Expression, env: Env, want?: string, asTest = false): { b: Bind[]; t: Term } {
    if (!matters(node)) {
      try { return { b: [], t: exact(node, env, want) }; } catch (x) { if (!(x instanceof Inexact)) throw x; }
      const inner = strip(node), asks = asksNaN(node, env); // a test that depends on something followed is taken apart, so the link isn't lost
      if (!asTest && typeAt(node) === 'Bool' && (((ts.isBinaryExpression(inner) || ts.isPrefixUnaryExpression(inner)) && (followed(node, env) || asks)) || (asks && ts.isCallExpression(inner) && asksNumber(inner, env)))) { const t = test(node, env); return { b: t.b, t: bool(t.t) }; }
      const known = knownCall(node, env); if (known) return known;
      const ty = want ?? typeAt(node), x = temp(); if (ready && ty === 'Rat' && isReal(node, env)) env.real.add(x);
      return { b: [{ x, p: other(node, ty) }], t: T(x, ty, [x]) };
    }
    const e = node;
    if (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e) || ts.isAsExpression(e)) return value(e.expression, env, want);
    if (ts.isAwaitExpression(e)) {
      const c = strip(e.expression) as ts.Expression, fan = fanOut(c, env); if (fan) { const x = temp(); return { b: [...fan, { x, p: { k: 'other', ty: 'Val', throws: true, waits: true, note: '' } }], t: T(x, 'Val', [x]) }; }
      return called(c, env, true) ?? stop('this `await` touches guarded state in a way that is outside the subset', e);
    }
    if (ts.isCallExpression(e)) { const r = called(e, env, false); if (r) return r; }
    if (ts.isConditionalExpression(e)) {
      const c = test(e.condition, env), A = copy(env, c.t.yes), B = copy(env, c.t.no), a = value(e.whenTrue, A, want), b = value(e.whenFalse, B, want), x = temp(); if (a.t.ty !== b.t.ty) stop(`the two sides are different kinds of value (${a.t.ty} and ${b.t.ty})`, e);
      if (!couldBeNaN(a.t, A) && !couldBeNaN(b.t, B)) env.real.add(x);
      return { b: [...c.b, { x, p: { k: 'if', c: c.t, a: bindAll(a.b, { k: 'ret', t: a.t }), b: bindAll(b.b, { k: 'ret', t: b.t }) } }], t: T(x, a.t.ty, [x]) };
    }
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind, K = ts.SyntaxKind, sign = ({ [K.PlusToken]: '+', [K.MinusToken]: '-', [K.AsteriskToken]: '*' } as Record<number, string>)[op];
      if (sign && typeAt(e) === 'Rat') { const a = value(e.left, env, 'Rat'), b = value(e.right, env, 'Rat'); return { b: [...a.b, ...b.b], t: T(`(${a.t.s} ${sign} ${b.t.s})`, 'Rat', [...a.t.vars, ...b.t.vars]) }; }
      if (typeAt(e) === 'Bool') { const t = test(e, env); return { b: t.b, t: bool(t.t) }; }
    }
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) { const t = test(e, env); return { b: t.b, t: bool(t.t) }; }
    return stop('this touches guarded state in a way that is outside the subset', e);
  }
  // Whether something in it is followed: a value from guarded state or from a known call.
  const hasKnown = (n: ts.Node) => own(n, (x) => ts.isCallExpression(x) && (pathOf(x.expression) ?? '') in config.known);
  // A test on numbers, texts and yes or no that is understood completely, such as `n <= 0`.
  const understood = (e: ts.Expression, env: Env): boolean => { try { const { vars } = exactTest(e, env), all = [...env.vars.values()]; return vars.length > 0 && vars.every((x) => all.some((v) => v.s === x && SIMPLE_TYPES.has(v.ty))); } catch (x) { if (!(x instanceof Inexact)) throw x; return false; } };
  const followed = (n: ts.Node, env: Env) => hasKnown(n) || own(n, (x) => ts.isIdentifier(x) && env.tainted.has(symbolOf(x)!));
  function test(node: ts.Expression, env: Env): { b: Bind[]; t: Term } {
    const e = strip(node) as ts.Expression;
    if (!matters(e)) {
      try { return { b: [], t: exactTest(e, env) }; } catch (x) { if (!(x instanceof Inexact)) throw x; }
      const asked = asksNumber(e, env); if (asked) return asked;
      if (!followed(e, env) && !asksNaN(e, env)) { const x = temp(); return { b: [{ x, p: other(e, 'Bool') }], t: T(`(${x} = true)`, 'Prop', [x]) }; }
    }
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) { const t = test(e.operand, env); return { b: t.b, t: not(t.t) }; }
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind, K = ts.SyntaxKind;
      if (op === K.BarBarToken || op === K.AmpersandAmpersandToken) {
        const or = op === K.BarBarToken, a = test(e.left, env), b = test(e.right, copy(env, or ? a.t.no : a.t.yes)); if (!b.b.length) return { b: a.b, t: either(or, a.t, b.t, T(`(${a.t.s} ${or ? '∨' : '∧'} ${b.t.s})`, 'Prop', [...a.t.vars, ...b.t.vars])) };
        const x = temp(), right = bindAll(b.b, { k: 'ret', t: bool(b.t) }), left: IR = { k: 'ret', t: T(or ? 'true' : 'false', 'Bool') };
        return { b: [...a.b, { x, p: { k: 'if', c: a.t, a: or ? left : right, b: or ? right : left } }], t: either(or, a.t, b.t, T(`(${x} = true)`, 'Prop', [x])) };
      }
      const cmp = ({ [K.LessThanToken]: '<', [K.LessThanEqualsToken]: '≤', [K.GreaterThanToken]: '>', [K.GreaterThanEqualsToken]: '≥', [K.EqualsEqualsEqualsToken]: '=', [K.ExclamationEqualsEqualsToken]: '≠' } as Record<number, string>)[op];
      const gone = missing(e), v = gone && value(gone.x, env), r = v && isMissing(v.t, gone.yes); if (r) return { b: v.b, t: r };
      if (cmp) { const a = value(e.left, env), b = value(e.right, env); if (a.t.ty === b.t.ty && ['Rat', 'String', 'Bool'].includes(a.t.ty)) { const t = T(`(${a.t.s} ${cmp} ${b.t.s})`, 'Prop', [...a.t.vars, ...b.t.vars]), l = [...a.b, ...b.b]; return couldBeNaN(a.t, env) || couldBeNaN(b.t, env) ? maybe(l, t, cmp === '≠', [...namesIn(e.left, env), ...namesIn(e.right, env)]) : { b: l, t }; } }
    }
    const v = value(e, env, undefined, true); try { const t = truthy(v.t, e); return couldBeNaN(v.t, env) ? maybe(v.b, t, false, namesIn(e, env)) : { b: v.b, t }; } catch (x) { if (!(x instanceof Inexact)) throw x; if (matters(e)) return stop('this test is outside the subset', e); }
    const x = temp(); return { b: [...v.b, { x, p: { k: 'other', ty: 'Bool', throws: false, waits: false, note: '' } }], t: T(`(${x} = true)`, 'Prop', [x]) };
  }
  // Promise.all(list.map(async (x) => ...))
  function fanOut(e: ts.Expression, env: Env): Bind[] | undefined {
    if (!ts.isCallExpression(e) || pathOf(e.expression) !== 'Promise.all' || e.arguments.length !== 1) return undefined;
    const m = strip(e.arguments[0]); if (!ts.isCallExpression(m) || !ts.isPropertyAccessExpression(m.expression) || m.expression.name.text !== 'map' || m.arguments.length !== 1 || matters(m.expression)) return undefined;
    const f = strip(m.arguments[0]); if (!ts.isArrowFunction(f) || !f.modifiers?.some((x) => x.kind === ts.SyntaxKind.AsyncKeyword)) return undefined;
    const inner = copy(env), first: Bind[] = f.parameters.map((p) => { if (!ts.isIdentifier(p.name)) return stop('parameters of a fanned-out function have to be plain names', p); const x = nameFor(p.name.text, inner); inner.vars.set(symbolOf(p.name)!, T(x, typeAt(p), [x])); return { x, p: { k: 'other', ty: typeAt(p), throws: false, waits: false, note: '' } }; });
    inner.ret = 'Val'; inner.gives = { nan: false }; return [{ x: '_', p: other(m.expression, 'Unit') }, { x: '_', p: { k: 'fork', child: bindAll(first, functionBody(f, inner)) } }];
  }
  // Whether this could be a promise. When its type says nothing, it could.
  const maybePromise = (n: ts.Node): boolean => { const t = checker.getTypeAtLocation(n); return (t.isUnion() ? t.types : [t]).some((x) => !!(x.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) || !!checker.getPropertyOfType(checker.getApparentType(x), 'then')); };
  // `req.body.order as string` or `const order: string = req.body.order`: the type says a text, and nobody looked. If somebody sends `["x"]`, a `Set` never
  // has that one. So what a claim is told is followed to where its type was only said, also through objects and lists: `at` is which part of `node` counts,
  // and `*` any part. What a package says about itself is believed, and what a parameter says, unless it is what a server hands over: nobody checks that.
  const noType = (t: ts.Type) => !!(t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)), isOf = (t: ts.Type, want: string): boolean => (t.isUnion() ? t.types : [t]).every((x) => !!(x.flags & ((want === 'Rat' ? ts.TypeFlags.NumberLike : ts.TypeFlags.StringLike) | ts.TypeFlags.Undefined | ts.TypeFlags.Null | ts.TypeFlags.Never)) || (x.isIntersection() && x.types.some((y) => isOf(y, want))));
  const wasChecked = (s: ts.Symbol, use: ts.Node, want: string): boolean => { // `if (typeof order !== 'string') return` stands before it, in a block around it
    const not = (e: ts.Expression): boolean => { const x = strip(e); if (!ts.isBinaryExpression(x)) return false; if (x.operatorToken.kind === ts.SyntaxKind.BarBarToken) return not(x.left) || not(x.right); const [l, r] = [strip(x.left), strip(x.right)]; return (x.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken || x.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsToken) && ts.isTypeOfExpression(l) && ts.isIdentifier(strip(l.expression)) && symbolOf(strip(l.expression)) === s && ts.isStringLiteralLike(r) && r.text === (want === 'Rat' ? 'number' : 'string'); };
    const ends = (x: ts.Statement): boolean => ts.isReturnStatement(x) || ts.isThrowStatement(x) || (ts.isBlock(x) && !!x.statements.length && ends(x.statements.at(-1)!));
    if (!constant(s)) return false; for (let x = use; !ts.isSourceFile(x); x = x.parent) if (ts.isBlock(x.parent)) for (const y of x.parent.statements) { if (y === x) break; if (ts.isIfStatement(y) && not(y.expression) && ends(y.thenStatement)) return true; } return false;
  };
  const ELEMENT = new Set(['at', 'find', 'findLast', 'pop', 'shift', 'get']), SAME_LIST = new Set(['filter', 'slice', 'concat', 'sort', 'reverse', 'toSorted', 'toReversed', 'values', 'flat', 'map', 'flatMap', 'entries', 'with']), PUT_IN = new Set(['push', 'unshift', 'splice', 'fill', 'set', 'add']);
  const onlySaid = (node: ts.Node, want: string, checked = true, at: string[] = [], been = new Map<ts.Node, string[]>()): ts.Node | undefined => { // `checked`: a check makes it good
    const key = at.join('.'), had = been.get(node) ?? []; if (had.includes(key) || at.length > 9) return undefined; been.set(node, [...had, key]);
    const type = (x: ts.Node) => checker.getTypeAtLocation(x), go = (x: ts.Node | undefined, p = at): ts.Node | undefined => x && onlySaid(x, want, checked, p, been), e = node, or = (xs: readonly (ts.Node | undefined)[], p = at) => { for (const x of xs) { const r = x && lit(x, p); if (r) return r; } return undefined; };
    const lit = (x: ts.Node, p = at): ts.Node | undefined => (noType(type(x)) ? (ts.isIdentifier(strip(x)) && checked && wasChecked(symbolOf(strip(x))!, x, want) ? undefined : x) : go(x, p)), fits = (n: string) => at[0] === '*' || n === '*' || at[0] === n, rest = at[0] === '*' ? at : at.slice(1), nameOf = (n: ts.Node | undefined) => (n && (ts.isIdentifier(n) || ts.isStringLiteralLike(n) || ts.isNumericLiteral(n)) ? n.text : '*'), inBrackets = (n: ts.ElementAccessExpression) => { const x = strip(n.argumentExpression); return ts.isIdentifier(x) ? '*' : nameOf(x); };
    if (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e) || ts.isSatisfiesExpression(e) || ts.isAwaitExpression(e) || ts.isSpreadElement(e)) return go(e.expression);
    if (ts.isAsExpression(e) || ts.isTypeAssertionExpression(e)) { if (ts.isConstTypeReference(e.type)) return go(e.expression); const from = type(e.expression), to = type(e); return !noType(to) && (noType(from) || (isOf(to, want) && !isOf(from, want))) ? e : go(e.expression); }
    if (ts.isConditionalExpression(e)) return go(e.whenTrue) ?? go(e.whenFalse);
    if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) return noType(type(e.expression)) ? undefined : go(e.expression, [ts.isPropertyAccessExpression(e) ? e.name.text : inBrackets(e), ...at]);
    if (ts.isBinaryExpression(e)) { const k = e.operatorToken.kind; return k === ts.SyntaxKind.BarBarToken || k === ts.SyntaxKind.AmpersandAmpersandToken || k === ts.SyntaxKind.QuestionQuestionToken || (k === ts.SyntaxKind.PlusToken && want === 'Rat') ? go(e.left) ?? go(e.right) : k === ts.SyntaxKind.EqualsToken || k === ts.SyntaxKind.CommaToken ? go(e.right) : undefined; }
    if (ts.isObjectLiteralExpression(e)) { if (!at.length) return undefined; return or(e.properties.map((m) => (ts.isSpreadAssignment(m) ? undefined : ts.isPropertyAssignment(m) && fits(nameOf(m.name)) ? m.initializer : ts.isShorthandPropertyAssignment(m) && fits(m.name.text) ? m.name : undefined)), rest) ?? or(e.properties.map((m) => (ts.isSpreadAssignment(m) ? m.expression : undefined))); }
    if (ts.isArrayLiteralExpression(e)) return at.length ? or(e.elements.map((x) => (ts.isSpreadElement(x) ? undefined : x)), rest) ?? or(e.elements.map((x) => (ts.isSpreadElement(x) ? x.expression : undefined)), ['*', ...rest.filter((x) => x !== '*')]) : undefined;
    if (ts.isNewExpression(e)) return at.length ? or(e.arguments ?? [], ['*']) : undefined; // `new Order(req.body.order).id`
    if (ts.isCallExpression(e)) {
      const b = bodyOf(e.expression), c = strip(e.expression); if (b && ts.isClassLike(b)) return undefined;
      if (!b) { // of a package, or JavaScript's own: of a list, it gives what is in there
        if (ts.isPropertyAccessExpression(c) && (ELEMENT.has(c.name.text) || SAME_LIST.has(c.name.text))) { const r = noType(type(c.expression)) ? undefined : go(c.expression, ELEMENT.has(c.name.text) ? ['*', ...at] : ['*', ...at.slice(1)]); if (r) return r; if (/^(map|flatMap|concat|with)$/.test(c.name.text)) for (const a of e.arguments) { const f = strip(a), r = ts.isArrowFunction(f) || ts.isFunctionExpression(f) ? back(f, at.slice(1)) : lit(a, at); if (r) return r; } }
        // `c.req.json<{ order: string }>()`: nothing that it is given has this type, so whoever calls it only says what comes out
        const d = checker.getResolvedSignature(e)?.declaration as ts.SignatureDeclaration | undefined, all = d?.typeParameters ?? []; if (d?.type && all.some((t) => names(d.type!, t.name.text) && !d.parameters.some((q) => q.type && names(q.type, t.name.text)))) return e;
        return all.length ? or(e.arguments.filter((a) => !ts.isArrowFunction(strip(a)) && !isOf(type(a), want)), /^(Object|Array|Promise)\./.test(c.getText()) ? ['*', ...at] : at) : undefined; // `Promise.all([…])`, `Object.values(…)`
      }
      return back(b as Exclude<Body, ts.ClassLikeDeclaration>, at); // what a function of this project gives back
    }
    if (!ts.isIdentifier(e)) return undefined; const s = symbolOf(e), d = s?.declarations?.[0]; if (!s || !d || !ofProject.has(d.getSourceFile()) || (checked && !at.length && wasChecked(s, e, want))) return undefined;
    // `o.id = req.body.order` and `ids.push(req.body.order)`
    if (at.length) for (const f of project) { let r: ts.Node | undefined; walk(f, (n) => {
      if (r || !ts.isIdentifier(n) || n.text !== e.text || symbolOf(n) !== s) return; let x: ts.Node = up(n), i = 0, same = true; while ((ts.isPropertyAccessExpression(x.parent) || ts.isElementAccessExpression(x.parent)) && x.parent.expression === x) {
        const y = x.parent, k = ts.isPropertyAccessExpression(y) ? y.name.text : inBrackets(y); if (ts.isPropertyAccessExpression(y) && PUT_IN.has(k) && ts.isCallExpression(y.parent) && y.parent.expression === y && same) { r ??= or([...y.parent.arguments], at.slice(i + 1)); return; }
        same &&= i >= at.length || at[i] === '*' || k === '*' || at[i] === k; i++; x = up(y);
      }
      if (i && same && ts.isBinaryExpression(x.parent) && x.parent.left === x && x.parent.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && x.parent.operatorToken.kind <= ts.SyntaxKind.LastAssignment) r ??= lit(x.parent.right, at.slice(i));
    }); if (r) return r; }
    let of: ts.Node = d, p = at; while (ts.isBindingElement(of) || ts.isBindingName(of)) { if (ts.isBindingElement(of)) { if (of.initializer) { const r = lit(of.initializer, p); if (r) return r; } p = [of.dotDotDotToken ? '*' : ts.isObjectBindingPattern(of.parent) ? nameOf(of.propertyName ?? of.name) : '*', ...p]; } of = of.parent; }
    if (ts.isVariableDeclaration(of)) {
      const each = of.parent.parent; if (ts.isForOfStatement(each) && each.initializer === of.parent) return noType(type(each.expression)) && !noType(type(of.name)) ? each.expression : go(each.expression, ['*', ...p]);
      if (of.type && of.initializer && noType(type(of.initializer)) && !noType(type(of.name))) return of; for (const v of newValues(s)) { const r = noType(type(v)) && !noType(checker.getTypeOfSymbol(s)) ? v : go(v, at); if (r) return r; } return go(of.initializer, p);
    }
    if (!ts.isParameter(of) || of.parent === maker) return undefined; if (of.parent === handler) return handedOverBy(of, p, want); const f = of.parent, i = f.parameters.indexOf(of); // of a function here, such as `const pay = async (order: string) => …`
    const on = up(f).parent; if (ts.isCallExpression(on) && on.arguments.some((a) => strip(a) === f) && ts.isPropertyAccessExpression(strip(on.expression)) && !bodyOf(on.expression)) return noType(type((strip(on.expression) as ts.PropertyAccessExpression).expression)) ? undefined : go((strip(on.expression) as ts.PropertyAccessExpression).expression, ['*', ...p]); // `ids.map((id) => …)`
    const calls: ts.Expression[] = []; for (const x of project) walk(x, (n) => { if (ts.isCallExpression(n) && n.arguments[i] && bodyOf(n.expression) === f) calls.push(n.arguments[i]); });
    for (const a of calls) { const r = noType(type(a)) && !noType(type(of.name)) ? a : go(a, p); if (r) return r; } return undefined;
    function back(b: Exclude<Body, ts.ClassLikeDeclaration>, p: string[]): ts.Node | undefined {
      if (!ts.isBlock(b.body!)) return b.type && noType(type(b.body!)) ? b.body : go(b.body, p);
      let r: ts.Node | undefined; own(b.body, (n) => { if (ts.isReturnStatement(n) && n.expression) r ??= b.type && noType(type(n.expression)) ? n.expression : go(n.expression, p); return !!r; }); return r;
    }
  };
  const names = (n: ts.Node, name: string): boolean => { let yes = false; walk(n, (x) => { if (ts.isIdentifier(x) && x.text === name) yes = true; }); return yes; };
  // What a server hands over: `(req: { body: { order: string } }) => …`, `(req: Request<{}, {}, { order: string }>) => …` or `app.post<{ Body: { order: string } }>(…)`. If the
  // type of that part stands in this project, it was only said. But a part of the path, such as `:order`, is always a text, and the server looks itself
  // if there is a schema that says so: `{ schema: { body: { type: 'object', properties: { order: { type: 'string' } } } } }`.
  const handedOverBy = (of: ts.ParameterDeclaration, at: string[], want: string): ts.Node | undefined => {
    const f = up(of.parent), c = f.parent, written = (x: ts.Node | undefined): ts.ObjectLiteralExpression | undefined => { const o = x && strip(x), t = o && ts.isIdentifier(o) ? symbolOf(o) : undefined, d = t?.declarations?.[0]; return o && ts.isObjectLiteralExpression(o) ? o : d && constant(t) && ts.isVariableDeclaration(d) && d.initializer ? written(d.initializer) : undefined; };
    // the calls that are given the handler, here or by its name, and the route that each of them is for
    const given = ts.isCallExpression(c) && c.expression !== f ? [f] : usesOf(of.parent).refs.map(callee).filter((e) => ts.isCallExpression(e.parent) && e.parent.expression !== e), routes = given.map((e) => { for (let x: ts.Node = e; !ts.isSourceFile(x); x = x.parent) if (ts.isCallExpression(x) && x.arguments[0] && ts.isStringLiteralLike(x.arguments[0])) return x; return e.parent as ts.CallExpression; });
    const inIt = (o: ts.ObjectLiteralExpression | undefined, n: string): ts.Node | undefined => { if (!o || o.properties.some((m) => !m.name || ts.isComputedPropertyName(m.name))) return undefined; const m = o.properties.filter((m) => (m.name as ts.Identifier).text === n).at(-1); return m && ts.isPropertyAssignment(m) ? m.initializer : m && ts.isShorthandPropertyAssignment(m) ? m.name : undefined; };
    const inPath = (r: ts.CallExpression) => { const p = r.arguments[0]; return at.length > 1 && at.includes('params') && !!p && ts.isStringLiteralLike(p) && new RegExp(`[:{]${at.at(-1)!.replace(/\W/g, '\\$&')}\\b`).test(p.text); };
    const inSchema = (r: ts.CallExpression) => at.length > 1 && r.arguments.some((a) => {
      const o = written(a), all = written(inIt(o, 'schema')); if (!o || !all || inIt(o, 'attachValidation') || inIt(o, 'validatorCompiler')) return false;
      let of = written(inIt(all, at[0]) ?? (at[0] === 'query' ? inIt(all, 'querystring') : undefined)); for (const n of at.slice(1)) of = written(inIt(written(inIt(of, 'properties')), n)); const t = inIt(of, 'type'); return !!t && ts.isStringLiteralLike(strip(t)) && (want === 'Rat' ? /^(number|integer)$/ : /^string$/).test((strip(t) as ts.StringLiteral).text);
    });
    if (routes.length ? routes.every((r) => inPath(r) || inSchema(r)) : at[0] === 'params') return undefined; // a route that isn't in sight most likely has it in its path
    const part = (t: ts.Type | undefined, each: (m: ts.Symbol) => void): ts.Type | undefined => { for (const n of at) { if (!t || noType(t)) return t; const m: ts.Symbol | undefined = checker.getPropertyOfType(checker.getNonNullableType(t), n); if (!m) return undefined; each(m); t = checker.getTypeOfSymbol(m); } return t; };
    let last: ts.Node | undefined; part(checker.getTypeAtLocation(of), (m) => { const d = m.declarations?.[0]; last = d && ofProject.has(d.getSourceFile()) && (ts.isPropertySignature(d) || ts.isPropertyDeclaration(d)) ? d : undefined; });
    const i = of.parent.parameters.indexOf(of), anything = given.some((e) => { const q = checker.getContextualType(e as ts.Expression)?.getCallSignatures()[0]?.parameters[i], t = q && part(checker.getTypeOfSymbolAtLocation(q, of), () => {}); return !!t && noType(t); });
    if (of.type && anything && (last || !at.length)) return of; if (!last) return undefined;
    const said = (n: ts.Node, been: ts.Node[] = []): boolean => { let yes = false; walk(n, (x) => { if ((ts.isTypeLiteralNode(x) && inside(last!, x)) || (ts.isIdentifier(x) && symbolOf(x)?.declarations?.some((d) => inside(last!, d) || (ts.isTypeAliasDeclaration(d) && ofProject.has(d.getSourceFile()) && !been.includes(d) && said(d.type, [...been, d]))))) yes = true; }); return yes; };
    // `Request<…>` of a package, also as `type Req = Request<…>`
    const ofPackage = (n: ts.Node, been: ts.Node[] = []): boolean => { let yes = false; walk(n, (x) => { if (ts.isIdentifier(x)) for (const d of symbolOf(x)?.declarations ?? []) { const file = d.getSourceFile(); if (program.isSourceFileDefaultLibrary(file) || been.includes(d)) continue; if (!ofProject.has(file)) yes = true; else if (ts.isTypeAliasDeclaration(d) || ts.isInterfaceDeclaration(d)) yes ||= ofPackage(d, [...been, d]); } }); return yes; };
    const byPackage = routes.some((r) => { const d = checker.getResolvedSignature(r)?.declaration; return !!d && !ofProject.has(d.getSourceFile()); }), v = ts.isVariableDeclaration(c) ? c.type : undefined;
    return [of.type, v].some((n) => n && said(n) && (byPackage || ofPackage(n))) || routes.some((r) => r.typeArguments?.some((t) => said(t))) ? last : undefined;
  };
  // A call that matters. JavaScript doesn't wait for a promise by itself: what stands behind the call runs before the call has ended. There is
  // no translation for that, so a promise has to be awaited where it is made. An `await` lets others run even if there is no promise.
  function called(e: ts.Expression, env: Env, awaited: boolean): { b: Bind[]; t: Term } | undefined {
    if (!ts.isCallExpression(e)) return undefined;
    const now = (promise: boolean): void => { if (promise && !awaited) stop('this call touches guarded state and gives back a promise, so it needs an `await` right here', e); };
    const callee = strip(e.expression), s = symbolOf(callee);
    const p = pathOf(e.expression) ?? '', done = (b: Bind[], s: string, ty: string, vars: string[], join: boolean) => { const x = temp(); return { b: [...b, { x, p: { k: 'call' as const, s, ty, vars, join } }], t: T(x, ty, [x]) }; };
    if ((p in config.effects || p in config.paid || (s && relevant.has(s))) && e.arguments.some(ts.isSpreadElement)) stop('spread arguments are outside the subset', e);
    if (p in config.effects) {
      const promise = maybePromise(e); now(promise); seen.add(e); const keep = config.effectArgs?.[p], first: Bind[] = [], told: (Term | undefined)[] = [];
      e.arguments.forEach((a, i) => { // in the order in which they are worked out
        if (!keep || keep.includes(i)) { const v = value(a, env); first.push(...v.b); told[i] = v.t; }
        else if (matters(a)) stop('an argument that is left out touches guarded state', a); else first.push(...aside(a));
      });
      const args = (keep ?? told.map((_, i) => i)).flatMap((i) => told[i] ?? []); // in the order that the settings say
      const c = ready?.calls[config.effects[p]]; if (c) {
        const types = args.map((a) => a.ty), list = (l: string[]) => l.map((x) => WORD[x] ?? 'something else').join(' and ') || 'nothing', ty = typeAt(e);
        if (args.length === c.takes.length) (keep ?? told.map((_, i) => i)).forEach((i, k) => {
          const a = e.arguments[i], want = c.takes[k], word = want === 'Rat' ? 'number' : 'string', said = a && (want === 'String' || want === 'Rat') ? onlySaid(a, want, args[k].ty === want) : undefined, name = a && ts.isIdentifier(strip(a)) ? a.getText() : 'id';
          if (said) stop(`\`${a.getText()}\` is only said to be ${WORD[want]}, and it could be something else, such as a list. Take it without that type, and look first, as in \`if (typeof ${name} !== '${word}') return\``, said);
        });
        // `req.body` can be anything, and TypeScript lets it through
        if (types.length === c.takes.length) (keep ?? told.map((_, i) => i)).forEach((i, k) => { const a = e.arguments[i]; if (types[k] !== c.takes[k] && a && checker.getTypeAtLocation(a).flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) stop(`\`${a.getText()}\` could be anything, and not only ${WORD[c.takes[k]]}: take it into a \`const\` and look first, as in \`if (typeof ${ts.isIdentifier(a) ? a.text : 'id'} !== '${c.takes[k] === 'Rat' ? 'number' : 'string'}') return\``, a); });
        if (types.join() !== c.takes.join()) stop(`\`${config.effects[p]}\` has to be told ${list(c.takes)}, and this tells it ${list(types)}: "effectArgs" can say which arguments count, such as {"${p}": [1]}`, e);
        if (c.gives !== 'Unit' && ty !== c.gives) stop(`\`${config.effects[p]}\` answers with ${WORD[c.gives]}, and this doesn't`, e);
        told.forEach((t, i) => { if (t && couldBeNaN(t, env)) stop(fromEntry(e.arguments[i]) ? once(e.arguments[i].getText()) : NAN, e.arguments[i]); });
        const r = done(first, `${promise ? 'later' : 'now'} (${[config.effects[p], ...args.map((a) => a.s)].join(' ')})`, c.gives, args.flatMap((a) => a.vars), awaited && !promise); if (c.gives === 'Rat') env.real.add(r.t.s); if (ty === c.gives) return r;
        const x = temp(); return { b: [...r.b, { x, p: { k: 'other', ty, throws: false, waits: false, note: '' } }], t: T(x, ty, [x]) }; // an answer that the claim doesn't know
      }
      return done(first, [config.effects[p], ...args.map((a) => a.s)].join(' '), SIMPLE_TYPES.has(typeAt(e)) ? typeAt(e) : 'Unit', args.flatMap((a) => a.vars), awaited && !promise); // what is waited for in it, the Lean side says
    }
    if (p in config.paid) {
      now(true); seen.add(e); const first = e.arguments.flatMap(aside), vars: string[] = [], args = e.arguments.map((a) => { try { return exact(a, env); } catch { return undefined; } });
      if (e.arguments.some(matters)) stop('an argument of a paid call touches guarded state', e);
      const lean = config.paid[p].lean.replace(/\$(\d+)/g, (_, i) => { const a = args[Number(i)] ?? stop(`argument ${Number(i) + 1} of this has to be a constant the tool can follow`, e); vars.push(...a.vars); return a.s; });
      const owner = config.owner.map((name) => { const s = checker.resolveName(name, e, ts.SymbolFlags.Variable, false), v = s && env.vars.get(s); if (!v || v.ty !== 'String') return stop(`a paid call has to be where \`${name}\` says whose it is`, e); vars.push(...v.vars); return v.s; });
      return done(first, `${lean} ${owner.join(' ')}`, 'Paid', vars, awaited);
    }
    if (p in config.runsOnce) { now(true); const f = e.arguments[0] && strip(e.arguments[0]); if (e.arguments.length !== 1 || !f || !ts.isArrowFunction(f)) return stop(`\`${p}\` takes one function here`, e); const j = thunk(f, env); return done([], `${config.runsOnce[p]} ${j.s}`, j.ty, j.vars, awaited); }
    if (s && env.vars.get(s)?.ty.startsWith('P ')) { now(true); return done(e.arguments.flatMap(aside), env.vars.get(s)!.s, env.vars.get(s)!.ty.slice(2), env.vars.get(s)!.vars, awaited); }
    if (s && relevant.has(s) && ts.isIdentifier(callee)) {
      seen.add(callee); const f = makeFn(s, (index, field) => { const a = e.arguments[index], lit = a && strip(a), prop = field && lit && ts.isObjectLiteralExpression(lit) ? lit.properties.find((x) => x.name?.getText() === field) : undefined, of = !field ? a : prop && (ts.isPropertyAssignment(prop) ? prop.initializer : ts.isShorthandPropertyAssignment(prop) ? prop.name : undefined); return !a || (!!of && !matters(of) && isReal(of, env)); }); now(f.async || maybePromise(e)); const vars: string[] = [], first: Bind[] = [], got = new Map<Param, string>();
      const anything = (ty: string, real = false): string => { if (real) stop(NAN, e); const x = temp(); first.push({ x, p: { k: 'other', ty, throws: false, waits: false, note: '' } }); vars.push(x); return x; };
      const give = (q: Param, a: ts.Expression): string => {
        if (q.ty.startsWith('P ')) { const g = strip(a); if (!ts.isArrowFunction(g)) return stop('this has to be written as `() => ...` where it is passed', a); const j = thunk(g, env); vars.push(...j.vars); return j.s; }
        if (matters(a)) stop('an argument touches guarded state', a);
        const v = value(a, env, q.ty); first.push(...v.b); if (v.t.ty !== q.ty && q.ty === 'Val') return anything('Val');
        vars.push(...v.t.vars); if (v.t.ty !== q.ty) stop(`expected ${q.ty}, got ${v.t.ty}`, a); if (q.real && couldBeNaN(v.t, env)) stop(NAN, a); return v.t.s;
      };
      // The arguments, and the parts of an object, in the order in which they stand: also those that the function doesn't use can wait or fail.
      e.arguments.forEach((a, i) => {
        const of = f.params.filter((q) => q.index === i), lit = strip(a), whole = of.find((q) => !q.field); if (whole) { got.set(whole, give(whole, a)); return; }
        if (of.length && matters(a)) stop('an argument touches guarded state', a);
        if (!of.length || !ts.isObjectLiteralExpression(lit) || lit.properties.some(ts.isSpreadAssignment)) { first.push(...aside(a)); return; }
        for (const prop of lit.properties) {
          const to = of.filter((q) => q.field === prop.name?.getText()), from = ts.isPropertyAssignment(prop) ? prop.initializer : ts.isShorthandPropertyAssignment(prop) ? prop.name : undefined;
          if (!to.length || !from) first.push(...aside(prop)); else for (const q of to) got.set(q, give(q, from));
        }
      });
      f.node.parameters.forEach((p, i) => { const a = e.arguments[i]; if (a && apartThrows(p.name, a)) first.push(FAILS); }); // only after all of them, the function takes them apart
      const args = f.params.map((q) => got.get(q) ?? (e.arguments[q.index] ? anything(q.ty, q.real) : q.dflt ?? (q.ty === 'Val' ? 'Val.undefined' : q.ty.startsWith('Option') ? 'none' : stop('an argument is missing', e))));
      const r = done(first, [f.name, 'o', ...args].join(' '), f.ret, vars, awaited); if (!f.nan) env.real.add(r.t.s); return r;
    }
    return undefined;
  }
  function thunk(f: ts.ArrowFunction, env: Env): Term {
    if (f.parameters.length) stop('a function passed here takes no parameters', f);
    const inner = copy(env); inner.gives = { nan: false }; inner.ret = promiseMaker(f) ?? stop('a function passed here has to give back a promise', f); const ir = functionBody(f, inner), vars = [...free(ir)];
    const body = show(tidy(ir), 4); return T(body.includes('\n') ? `(do\n        ${body})` : `(${body})`, inner.ret, vars);
  }
  const free = (ir: IR): Set<string> => { const r = new Set<string>(), add = (l: string[]) => l.forEach((x) => r.add(x)), go = (i: IR): void => { switch (i.k) { case 'ret': case 'throw': add(i.t.vars); break; case 'call': add(i.vars); break; case 'bind': go(i.p); go(i.rest); break; case 'let': add(i.t.vars); go(i.rest); break; case 'if': add(i.c.vars); go(i.a); go(i.b); break; case 'catch': go(i.p); go(i.h); break; case 'then': go(i.p); go(i.rest); break; case 'loop': go(i.p); break; case 'fork': go(i.child); } }; go(ir); return r; };

  // ---- statements ----
  function functionBody(f: ts.FunctionLikeDeclaration, env: Env): IR {
    if (f.asteriskToken) stop('generators are outside the subset', f);
    if (!ts.isBlock(f.body!)) { const e = f.body as ts.Expression; return returned(e, env, 'tail', f); }
    return block([...f.body.statements], env, 'tail');
  }
  const inTry = (n: ts.Node): boolean => { for (let x = n; x.parent && !ts.isFunctionLike(x); x = x.parent) if (ts.isTryStatement(x.parent) && x.parent.tryBlock === x) return true; return false; };
  const promised = (n: ts.Node) => !!settled(checker.getTypeAtLocation(n));
  const give = (t: Term, mode: Mode): IR => ({ k: 'ret', t: mode === 'flow' ? T(`(.done ${t.s})`, '', t.vars) : t });
  function returned(e: ts.Expression, env: Env, mode: Mode, at: ts.Node): IR {
    if (mode === 'unit') return stop('a return here is outside the subset', at);
    if (inTry(e) && !ts.isAwaitExpression(strip(e)) && !(ts.isConditionalExpression(strip(e)) && matters(e)) && maybePromise(e)) stop('without `await`, the `catch` here never sees what goes wrong in this promise: write `return await`', e);
    // An answer of another kind than the function's, such as a text from a request handler: it is given back, and which one it is isn't followed.
    const answer = (b: Bind[]): IR => { const x = temp(); return bindAll([...b, { x, p: { k: 'other', ty: 'Val', throws: false, waits: false, note: '' } }], give(T(x, 'Val', [x]), mode)); };
    const known = matters(e) ? undefined : knownCall(e, env, true); if (known && couldBeNaN(known.t, env)) env.gives.nan = true; if (known && known.t.ty === env.ret) return bindAll(known.b, give(known.t, mode)); if (known && env.ret === 'Val') return answer(known.b);
    if (!matters(e)) { try { if (maybePromise(e)) throw new Inexact('a promise'); const t = exact(e, env, env.ret); if (couldBeNaN(t, env)) env.gives.nan = true; return env.ret === 'Val' && t.ty !== 'Val' ? answer([]) : give(t, mode); } catch (x) { if (!(x instanceof Inexact)) throw x; } if (ready && !isReal(e, env)) env.gives.nan = true; return { k: 'other', ty: mode === 'flow' ? `(Flow ${env.ret})` : env.ret, throws: canThrow(e), waits: waits(e) || maybePromise(e), note: 'done' }; }
    const c = strip(e) as ts.Expression; // `return f(...)` and `return cond ? f(...) : g(...)` in an async function also wait for it
    if (ts.isConditionalExpression(c)) { const t = test(c.condition, env); return bindAll(t.b, { k: 'if', c: t.t, a: returned(c.whenTrue, copy(env, t.t.yes), mode, at), b: returned(c.whenFalse, copy(env, t.t.no), mode, at) }); }
    const v = ts.isCallExpression(c) && promised(c) ? called(c, env, true) ?? stop('this call is outside the subset', c) : value(c, env, env.ret);
    if (v.t.ty !== env.ret && env.ret === 'Val') return answer(v.b);
    if (v.t.ty !== env.ret) stop(`this gives back ${v.t.ty}, and the function ${env.ret}`, e);
    if (couldBeNaN(v.t, env)) env.gives.nan = true; return bindAll(v.b, give(v.t, mode));
  }
  function block(list: ts.Statement[], env: Env, mode: Mode): IR {
    const [s, ...rest] = list, after = () => block(rest, env, mode);
    if (!s) return mode === 'flow' ? { k: 'end', s: '.next' } : { k: 'end', s: mode === 'unit' || env.ret === 'Unit' ? '()' : env.ret === 'Val' ? 'Val.undefined' : stop('this function can end without giving anything back', env.at) };
    if (ts.isFunctionDeclaration(s) || ts.isEmptyStatement(s)) return after();
    if (ts.isBlock(s)) return block([...s.statements, ...rest], env, mode);
    const tainted = (n: ts.Node) => followed(n, env);
    if (ts.isVariableStatement(s)) {
      const binds: Bind[] = [];
      for (const d of s.declarationList.declarations) {
        const init = d.initializer, isLet = !isConst(d); if (!init) continue;
        const sym = ts.isIdentifier(d.name) ? symbolOf(d.name) : undefined; if (sym && fns.has(sym)) continue;
        const taint = matters(init) || tainted(init) || hasKnown(init);
        if (ts.isIdentifier(d.name)) {
          const pth = pathOf(init); if (pth && isGuardedPath(pth) && !ts.isCallExpression(strip(init))) { if (pth in config.paid && !isLet) continue; stop('guarded state can\'t be given another name', d); }
          const v = value(init, env); binds.push(...v.b); if (isLet) continue;
          const later = laterKnown(d.name); if (later) { const x = nameFor(d.name.text, env); binds.push({ x, p: { k: 'other', ty: later, throws: false, waits: false, note: '' } }); env.vars.set(sym!, { ...T(x, later, [x]), onlyIf: true }); if (taint) env.tainted.add(sym!); continue; }
          const real = !couldBeNaN(v.t, env), x = nameFor(d.name.text, env), last = binds.at(-1); // reuse the name the code uses
          if (last && last.x === v.t.s && v.b.length) { last.x = x; } else binds.push({ x, t: v.t });
          env.vars.set(sym!, { ...T(x, v.t.ty, [x]), yes: v.t.yes, no: v.t.no }); if (real) env.real.add(x); if (taint) env.tainted.add(sym!);
        } else {
          const v = value(init, env), record = Object.values(config.known).find((k) => k.type === v.t.ty); binds.push(...v.b); if (apartThrows(d.name, init)) binds.push(FAILS);
          const each = (p: ts.BindingName) => { if (ts.isIdentifier(p)) return; for (const el of p.elements) { if (ts.isOmittedExpression(el)) continue; if (!ts.isIdentifier(el.name)) { each(el.name); continue; }
            const x = nameFor(el.name.text, env), later = laterKnown(el.name), ty = later ?? typeAt(el.name), key = (el.propertyName ?? el.name).getText(), y = symbolOf(el.name)!, plain = p === d.name && ts.isObjectBindingPattern(p) && !el.initializer && !el.dotDotDotToken;
            const part = plain && record && key in record.fields ? fieldOf(v.t, key, record.fields[key], false) : undefined; if (part) env.tainted.add(y);
            if (part) { binds.push({ x, t: part }); env.vars.set(y, T(x, part.ty, [x])); }
            else if (plain && v.t.ty === 'Paid' && key === receipt.field) { binds.push({ x, t: T(`${v.t.s}.${key}`, receipt.type, v.t.vars) }); env.vars.set(y, T(x, receipt.type, [x])); }
            else { binds.push({ x, p: { k: 'other', ty, throws: false, waits: false, note: '' } }); env.vars.set(y, { ...T(x, ty, [x]), ...(later ? { onlyIf: true } : {}) }); } } };
          each(d.name);
        }
      }
      return bindAll(binds, after());
    }
    if (!matters(s) && !(ts.isIfStatement(s) && (returns(s) || own(s, ts.isThrowStatement)) && (tainted(s.expression) || understood(s.expression, env) || asksNaN(s.expression, env))) && !ts.isReturnStatement(s) && !ts.isThrowStatement(s) && !jumps(s)) {
      const throws = canThrow(s), w = waits(s);
      if (!returns(s)) return !throws && !w ? after() : { k: 'then', how: 'bind', p: { k: 'other', ty: 'Unit', throws, waits: w, note: '' }, rest: after() };
      if (mode === 'unit') stop('a return here is outside the subset', s);
      env.gives.nan = true; return { k: 'then', how: mode === 'flow' ? 'seq' : 'orElse', p: { k: 'other', ty: `(Flow ${env.ret})`, throws, waits: w, note: '' }, rest: after() };
    }
    // Both end this round. That no other follows a `break` isn't said: any number of rounds can follow, so also none.
    if (ts.isBreakOrContinueStatement(s)) return s.label ? stop('a label is outside the subset', s) : { k: 'end', s: '.next' };
    if (ts.isReturnStatement(s)) return s.expression ? returned(s.expression, env, mode, s) : give(T(env.ret === 'Val' ? 'Val.undefined' : '()', env.ret), mode);
    if (ts.isThrowStatement(s)) { if (matters(s.expression)) stop('this throw touches guarded state', s); try { const t = exact(s.expression, env); if (t.ty === 'Err') return { k: 'throw', t }; } catch (x) { if (!(x instanceof Inexact)) throw x; } return bindAll(waits(s.expression) ? aside(s.expression) : [], { k: 'other', ty: '!', throws: true, waits: false, note: 'throw' }); }
    if (ts.isExpressionStatement(s)) {
      const e = strip(s.expression) as ts.Expression, target = ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken ? e : undefined;
      if (target && (matters(target.left) || !ts.isIdentifier(target.left))) stop('this assignment is outside the subset', s);
      const v = value(target ? target.right : e, env); return bindAll(v.b, after());
    }
    if (ts.isIfStatement(s)) {
      const c = test(s.expression, env), A = [s.thenStatement], B = s.elseStatement ? [s.elseStatement] : [];
      if (!rest.length) return bindAll(c.b, { k: 'if', c: c.t, a: block(A, copy(env, c.t.yes), mode), b: block(B, copy(env, c.t.no), mode) });
      if (leaves(s.thenStatement)) return bindAll(c.b, { k: 'if', c: c.t, a: block(A, copy(env, c.t.yes), mode), b: block([...B, ...rest], copy(env, c.t.no), mode) });
      if (jumps(s)) return bindAll(c.b, { k: 'if', c: c.t, a: block([...A, ...rest], copy(env, c.t.yes), mode), b: block([...B, ...rest], copy(env, c.t.no), mode) }); // what comes after is written twice
      const m: Mode = returns(s) ? 'flow' : 'unit'; if (m === 'flow' && mode === 'unit') stop('a return here is outside the subset', s);
      return bindAll(c.b, { k: 'then', how: m === 'unit' ? 'bind' : mode === 'flow' ? 'seq' : 'orElse', p: { k: 'if', c: c.t, a: block(A, copy(env, c.t.yes), m), b: block(B, copy(env, c.t.no), m) }, rest: after() });
    }
    if (ts.isTryStatement(s)) {
      if (s.finallyBlock) stop('`finally` around guarded state is outside the subset', s); if (rest.length && jumps(s)) stop('`break` or `continue` in a `try` that something follows is outside the subset', s);
      const m: Mode = !rest.length ? mode : returns(s) ? 'flow' : 'unit', body = block([...s.tryBlock.statements], copy(env), m), inner = copy(env), v = s.catchClause!.variableDeclaration, x = v && ts.isIdentifier(v.name) ? nameFor(v.name.text, inner) : '_';
      if (v && ts.isIdentifier(v.name)) { inner.vars.set(symbolOf(v.name)!, T(x, 'Err', [x])); if (matters(s.tryBlock)) inner.tainted.add(symbolOf(v.name)!); }
      const p: IR = { k: 'catch', p: body, e: x, h: bindAll(v && !ts.isIdentifier(v.name) ? [FAILS] : [], block([...s.catchClause!.block.statements], inner, m)) };
      return !rest.length ? p : { k: 'then', how: m === 'unit' ? 'bind' : mode === 'flow' ? 'seq' : 'orElse', p, rest: after() };
    }
    if (ts.isForStatement(s) || ts.isWhileStatement(s) || ts.isDoStatement(s) || (ts.isForOfStatement(s) && !s.awaitModifier)) {
      if (returns(s) && mode === 'unit') stop('a return here is outside the subset', s);
      const [first, p] = round(s, env), test = ts.isForStatement(s) ? s.condition : s.expression, endless = !test || test.kind === ts.SyntaxKind.TrueKeyword;
      // An endless loop never gets to its end, and a function may stop with one without giving anything back.
      const never = !rest.length && mode === 'tail' && !['Unit', 'Val'].includes(env.ret) && endless && !jumps(s.statement, ts.isBreakStatement as typeof ts.isBreakOrContinueStatement); if (never) env.gives.nan = true;
      return bindAll(first, { k: 'then', how: !returns(s) ? 'bind' : mode === 'flow' ? 'seq' : 'orElse', p: { k: 'loop', ty: returns(s) ? env.ret : 'Unit', p }, rest: never ? { k: 'other', ty: env.ret, throws: false, waits: false, note: '' } : after() });
    }
    return stop(`${ts.SyntaxKind[s.kind]} around guarded state is outside the subset`, s);
  }
  // One round of a loop, and what comes before the first. How often it runs isn't followed: `Prog.loop` says any number of times. So a round
  // can start with what the loop does between two rounds, such as `i++`: the first one then does a bit too much that doesn't matter.
  function round(s: ts.ForStatement | ts.WhileStatement | ts.DoStatement | ts.ForOfStatement, outer: Env): [Bind[], IR] {
    const apart = (n: ts.Node | undefined): Bind[] => (!n ? [] : matters(n) ? stop('this part of a loop touches guarded state, which is outside the subset', n) : aside(n)), env = copy(outer), body = () => block([s.statement], env, 'flow'), end: IR = { k: 'end', s: '.next' };
    if (ts.isForStatement(s) || ts.isWhileStatement(s)) {
      const cond = ts.isForStatement(s) ? s.condition : s.expression, c = cond?.kind === ts.SyntaxKind.TrueKeyword ? undefined : cond, between = ts.isForStatement(s) ? apart(s.incrementor) : [], t = c && test(c, env); for (const x of t?.t.yes ?? []) env.real.add(x);
      return [ts.isForStatement(s) ? apart(s.initializer) : [], bindAll(between, t ? bindAll(t.b, { k: 'if', c: t.t, a: body(), b: end }) : body())];
    }
    if (ts.isDoStatement(s)) { const x = temp(); return [[], bindAll([...apart(s.expression), { x, p: { k: 'other', ty: 'Bool', throws: false, waits: false, note: '' } }], { k: 'if', c: T(`(${x} = true)`, 'Prop', [x]), a: body(), b: end })]; }
    const list = checker.getTypeAtLocation(s.expression), plain = !maybeNothing(s.expression) && (checker.isArrayType(list) || checker.isTupleType(list) || only(s.expression, ts.TypeFlags.StringLike)), each: Bind[] = plain ? [] : [FAILS], start = [...apart(s.expression), ...each];
    if (!ts.isVariableDeclarationList(s.initializer)) { if (!ts.isIdentifier(s.initializer)) stop('this loop is outside the subset', s.initializer); return [start, bindAll(each, body())]; }
    const names = (p: ts.BindingName): void => {
      if (!ts.isIdentifier(p)) { each.push(FAILS); for (const x of p.elements) if (!ts.isOmittedExpression(x)) { if (matters(x) || waits(x)) stop('this loop is outside the subset', x); names(x.name); } return; }
      const x = nameFor(p.text, env), ty = typeAt(p), v = symbolOf(p)!; if (!constant(v)) return;
      env.vars.set(v, T(x, ty, [x])); each.push({ x, p: { k: 'other', ty, throws: false, waits: false, note: '' } }); if (followed(s.expression, outer)) env.tainted.add(v);
    };
    names(s.initializer.declarations[0].name); return [start, bindAll(each, body())];
  }

  // drop what isn't used, and put neighbours that aren't looked into together
  function tidy(i: IR): IR {
    switch (i.k) {
      case 'bind': { const p = tidy(i.p), rest = tidy(i.rest), used = free(rest).has(i.x); if (rest.k === 'ret' && rest.t.s === i.x && !(p.k === 'let')) return p; if (used) return { ...i, p, rest };
        if (p.k === 'ret') return rest; if (p.k === 'other') return p.throws || p.waits ? tidy({ k: 'then', how: 'bind', p: { ...p, ty: 'Unit' }, rest }) : rest; return { k: 'then', how: 'bind', p, rest }; }
      case 'let': { const rest = tidy(i.rest); return free(rest).has(i.x) ? { ...i, rest } : rest; }
      case 'then': { const p = tidy(i.p), rest = tidy(i.rest); if (p.k === 'end' || p.k === 'ret') return rest;
        if (p.k === 'other' && i.how === 'bind' && rest.k === 'then' && rest.p.k === 'other') return { ...rest, p: { ...rest.p, throws: p.throws || rest.p.throws, waits: p.waits || rest.p.waits } };
        if (p.k === 'other' && i.how === 'bind' && rest.k === 'other' && rest.note !== 'throw') return { ...rest, throws: p.throws || rest.throws, waits: p.waits || rest.waits };
        return { ...i, p, rest }; }
      case 'if': return { ...i, a: tidy(i.a), b: tidy(i.b) };
      case 'catch': return { ...i, p: tidy(i.p), h: tidy(i.h) };
      case 'fork': return { ...i, child: tidy(i.child) };
      case 'loop': return { ...i, p: tidy(i.p) };
      default: return i;
    }
  }
  function show(i: IR, d: number): string {
    const pad = '  '.repeat(d), nl = '\n' + pad, one = (p: IR, dd = d + 1): string => { const s = show(p, dd); return s.includes('\n') || p.k === 'bind' || p.k === 'let' || p.k === 'then' ? `(do${'\n' + '  '.repeat(dd)}${s})` : s; };
    switch (i.k) {
      case 'ret': return `.ret ${i.t.s}`; case 'end': return `.ret ${i.s}`; case 'throw': return `.throw ${i.t.s}`;
      case 'other': return i.note === 'throw' ? '(Prog.anyOf Err).bind .throw' : `${i.waits ? 'Prog.awaitAny' : i.throws ? 'Prog.run' : 'Prog.anyOf'} ${i.ty}`;
      case 'call': return i.join ? `Prog.join (${i.s})` : i.s;
      case 'bind': return `let ${i.x} ← ${one(i.p)}${nl}${show(i.rest, d)}`;
      case 'let': return `let ${i.x} := ${i.t.s}${nl}${show(i.rest, d)}`;
      case 'then': return i.how === 'bind' ? `let _ ← ${one(i.p)}${nl}${show(i.rest, d)}` : `Prog.${i.how} (${one(i.p)}) (do${nl}${show(i.rest, d)})`;
      case 'if': { const a = one(i.a), b = one(i.b); return `if ${i.c.s} then ${a}${nl}else ${b}`; }
      case 'catch': return `Prog.catch_ (${one(i.p)}) fun ${i.e} => ${one(i.h)}`;
      case 'loop': return `Prog.loop (α := ${i.ty}) (${one(i.p)})`;
      case 'fork': return `(Prog.anyOf Nat).bind (Prog.forkN ((${one(i.child, d + 2)}).bind fun _ => .ret ()))`;
    }
  }
  // `isRealAt`: whether the first call gives a number there that can't be NaN. Then every other call has to do so too.
  function makeFn(s: ts.Symbol, isRealAt: (index: number, field?: string) => boolean): Fn {
    const had = made.get(s); if (had) return had; if (busy.has(s)) stop(`${s.name} calls itself, which is outside the subset`, fns.get(s)); busy.add(s);
    const f = fns.get(s)!, env = newEnv(typeName(checker.getSignatureFromDeclaration(f)!.getReturnType()), f), params: Param[] = [];
    f.parameters.forEach((p, index) => {
      if (p.dotDotDotToken) stop('rest parameters are outside the subset', p);
      if (ts.isIdentifier(p.name)) { const job = promiseMaker(p), ty = job ? `P ${job}` : typeAt(p), x = nameFor(p.name.text, env); env.vars.set(symbolOf(p.name)!, T(x, ty, [x])); const real = !!ready && numeric(ty) && isRealAt(index); if (real) env.real.add(x); if (job) relevant.add(symbolOf(p.name)!); if (described.has(checker.getTypeAtLocation(p))) env.tainted.add(symbolOf(p.name)!);
        let dflt: string | undefined; if (p.initializer) try { dflt = exact(p.initializer, env).s; } catch (x) { if (!(x instanceof Inexact)) throw x; stop('this default is outside the subset', p.initializer); } params.push({ x, ty, index, dflt, real }); }
      else if (ts.isObjectBindingPattern(p.name)) for (const el of p.name.elements) { if (!ts.isIdentifier(el.name) || el.initializer || el.dotDotDotToken) stop('this parameter is outside the subset', el); const x = nameFor((el.name as ts.Identifier).text, env), ty = typeAt(el.name); env.vars.set(symbolOf(el.name)!, T(x, ty, [x])); const field = (el.propertyName ?? el.name).getText(), real = !!ready && numeric(ty) && isRealAt(index, field); if (real) env.real.add(x); params.push({ x, ty, index, field, real }); }
      else stop('this parameter is outside the subset', p);
    });
    const ir = tidy(functionBody(f, env)), used = free(ir), kept = params.filter((p) => used.has(p.x)), isAsync = !!settled(checker.getSignatureFromDeclaration(f)!.getReturnType());
    const r: Fn = { name: claim(leanName(s.name), f), node: f, params: kept, ret: env.ret, async: isAsync, nan: env.gives.nan };
    defs.push(`/-- ${where(f)} -/\ndef ${r.name} (o : Options)${kept.map((p) => ` (${p.x} : ${p.ty})`).join('')} : P ${env.ret} := do\n  ${show(ir, 1)}`); busy.delete(s); made.set(s, r); return r;
  }

  // ---- the whole program ----
  // params that are jobs count as something that matters, so find them first
  for (const s of [...relevant]) fns.get(s)!.parameters.forEach((p) => { if (ts.isIdentifier(p.name) && promiseMaker(p)) relevant.add(symbolOf(p.name)!); });
  const env = newEnv('Val', handler);
  // Its own parameters come from outside: any value, but the same one each time, unless the code changes it. Not so for objects, whose fields can change.
  const asked: Bind[] = [], ask = (p: ts.BindingName): void => {
    if (!ts.isIdentifier(p)) { for (const x of p.elements) if (!ts.isOmittedExpression(x)) ask(x.name); return; }
    const s = symbolOf(p), ty = typeAt(p); if (s) env.tainted.add(s); if (!constant(s) || !SIMPLE_TYPES.has(ty)) return;
    const x = nameFor(p.text, env); env.vars.set(s, T(x, ty, [x])); asked.push({ x, p: { k: 'other', ty, throws: false, waits: false, note: '' } });
  };
  // the limit that the claim is about
  function limit(l: string | number): string {
    if (typeof l === 'number') return `(${l} : Rat)`;
    let s = checker.resolveName(l, scope, ts.SymbolFlags.Variable, false); if (s && s.flags & ts.SymbolFlags.Alias) s = checker.getAliasedSymbol(s);
    const own = s && ownOption(s); if (own) return own.ty === 'Rat' ? own.s : stop(`\`${l}\` isn't a number, so it can't be the limit`, entryFn);
    const d = s?.declarations?.[0]; if (!d) return stop(`there is no \`${l}\` in ${config.entry.file}, which the settings name as the limit`);
    if (!constant(s) || !ts.isVariableDeclaration(d) || !ts.isSourceFile(d.parent.parent.parent) || !d.initializer) return stop(plain ? 'the limit has to have one value: a `const` at the top of a file' : 'the limit has to have one value, and not NaN: a `const` at the top of a file, a parameter that nothing changes, or a `const` at the start of the function that takes it from a parameter', d);
    try { const t = moduleConst(s.name, d.initializer); return t.ty === 'Rat' ? `${config.namespace}.${t.s}` : stop('the limit has to be a number', d); }
    catch (e) { if (!(e instanceof Inexact)) throw e; return stop(`the tool can't work out what \`${l}\` is. ${plain ? `Write it as a number, such as \`const LIMIT = 100\`. If it isn't known before the program runs, such as one from \`process.env\`, use a function that is given the limit, and gives back the one that handles a request: \`function make({ limit }: { limit: number }) { return async (…) => … }\`` : `If it isn't known before the program runs, give it to ${theEntry} as a parameter`}`, d); }
  }
  const about = `(${config.namespace}.request o)`, theorem = config.claim === 'once' ? `Once.NeverTwice ${about}` : config.claim === 'balance' ? `Balance.NeverBelowZero ${about}` : config.claim === 'limit' && config.limit !== undefined ? `Limit.NeverMoreThan ${limit(config.limit)} ${about}` : undefined;
  handler.parameters.forEach((p) => ask(p.name));
  const ir = tidy(bindAll(asked, functionBody(handler, env)));
  for (const f of [...made.keys(), ...pures.keys()]) if (f.declarations?.length !== 1) stop(`${f.name} is declared more than once, which is outside the subset`, f.declarations?.[0]);
  changed(ownFiles, checker, new Set([...made.keys(), ...pures.keys()]), (n) => stop('this is changed after it is made', n));
  for (const s of [...made.keys(), ...pures.keys()]) { const p = s.declarations?.[0]?.parent; if (p) read(p); }
  if (entryDecl && entryName && assigned.has(symbolOf(entryName!)!)) stop(`${theEntry} is changed after it is made`, entryFn);
  if (entryDecl && entryName && exportedElse(entryFile, checker, around ? entryName.text : config.entry.function, symbolOf(entryName!)!)) stop(`other files get something else as ${theEntry}`, entryFn);
  for (const f of config.files) walk(source(f), (n) => { if (ts.isParameter(n) && n.name.getText() === 'this') stop('a `this` parameter is outside the subset', n); });
  onlyRead(ownFiles, checker, new Set(objects.keys()), (n) => stop('this object could be changed here', n));
  defs.push(`/-- ${where(handler)}: one request, of any kind, from anyone -/\ndef request (o : Options) : P Unit := do\n  let _ ← (do\n      ${show(ir, 3)} : P Val)\n  .ret ()`);

  // Given to the entry itself: `makeFaucet({ store })`, `makeFaucet({ store: app.store })` or `makeFaucet(store)`
  const entrySymbol = entryName ? symbolOf(entryName) : around && (around as unknown as { symbol?: ts.Symbol }).symbol, isEntry = (e: ts.Node): boolean => { const s = symbolOf(e), d = s?.declarations?.[0]; return !!s && (s === entrySymbol || (!!around && !!d && ts.isExportAssignment(d) && strip(d.expression) === around) || (!!around && d === around)); };
  const handedOver = (n: ts.Node): boolean => {
    const it = ts.isPropertyAccessExpression(n.parent) && n.parent.name === n ? n.parent : n, p = it.parent, call = ts.isShorthandPropertyAssignment(p) || (ts.isPropertyAssignment(p) && p.initializer === it) ? p.parent.parent : p; if (!ts.isCallExpression(call) || call.expression === it) return false;
    return isEntry(call.expression) || (!!around && call !== p && call.arguments.length === 2 && isEntry(call.arguments[0]) && !bodyOf(call.expression)); // `server.register(routes, { db, bank })`
  };
  // only says that there is something with this name: in a type, a class, or an import or export that doesn't rename it
  const namesOnly = (n: ts.Node): boolean => ts.isTypeElement(n.parent) || ts.isPropertyDeclaration(n.parent) || ts.isImportClause(n.parent) || ((ts.isImportSpecifier(n.parent) || ts.isExportSpecifier(n.parent)) && !n.parent.propertyName);
  const unsaid = new Set<string>(); // with a page of your own about the calls, that page has to say why these don't matter
  // For a plain function, also the functions next to it that it calls. Nothing else may call those: other files, or whoever gets what this file exports.
  const readFns = plain ? [entryFn, ...[...made.keys()].map((s) => fns.get(s)!)] : [entryFn], covered = (n: ts.Node) => readFns.some((f) => inside(n, f));
  if (plain) {
    const file = checker.getSymbolAtLocation(entryFile), out = new Set(file ? checker.getExportsOfModule(file).map(target) : []); for (const s of made.keys()) if (out.has(s)) stop(`\`${s.name}\` is exported, so others can call it too, and that isn't in the claim`, fns.get(s));
  }
  const bothNames = (n: string) => (turned && n !== inClass(n) ? [n, inClass(n).replace(/^this\.#?/, '')] : [n]); // `this_db` was `this.db`, and is `db` everywhere else
  for (const n of turned && config.byType ? Object.keys(config.guarded) : []) for (const x of bothNames(n)) config.guarded[x] = config.guarded[n];
  const held = new Map<string, ts.Type[]>(); // what is behind each guarded name, by its type
  for (const f of readFns) walk(f, (n) => { if (!ts.isCallExpression(n) || !((pathOf(n.expression) ?? '') in config.effects)) return; const on = strip(n.expression); if (!ts.isPropertyAccessExpression(on)) return; for (const p of bothNames(pathOf(on.expression)!.split('.').at(-1)!)) held.set(p, [...(held.get(p) ?? []), checker.getTypeAtLocation(on.expression)]); });
  const alike = (name: string, x: ts.Type): boolean => (held.get(name) ?? []).some((t) => checker.isTypeAssignableTo(x, t) || checker.isTypeAssignableTo(t, x)), couldBe = (n: ts.Identifier): boolean => !config.byType || alike(n.text, checker.getTypeAtLocation(n)); // also as a smaller type, such as `{ refund(o: string): … }`
  // Where something shared is used: in what was read, by the name that the settings have. Anywhere else, only to call what the settings say is harmless.
  const holdsShared = (s: ts.Symbol, seen = new Set<ts.Symbol>()): boolean => isFile(s) && !seen.has(s) && !!seen.add(s) && checker.getExportsOfModule(s).some((x) => shared.has(target(x)) || holdsShared(target(x), seen)); // also in a file that it passes on
  const elsewhere = new Map<string, ts.Node>(), note = (path: string, n: ts.Node) => elsewhere.set(path, elsewhere.get(path) ?? n), isHarmless = (path: string) => config.harmless?.includes(path), looks = (path: string) => path in config.effects && LOOKS.has(config.effects[path]);
  // `at` is the store that `path` stands for, or was made there. What is done with it?
  const usedAs = (at: ts.Node): { at: ts.Node; more: string[] } => { const more: string[] = []; while (ts.isPropertyAccessExpression(at.parent) && at.parent.expression === at) { more.push(at.parent.name.text); at = up(at.parent); } return { at, more }; };
  const LATER = /^(then|catch|finally)$/; // `getBank().then((b) => …)` gives the store to a function
  const usesToo = (path: string, n: ts.Node) => stop(`${theEntry} uses \`${path}\` too, and what is done with it here isn't in the claim`, n);
  const justHarmless = (path: string, n: ts.Node, start: ts.Node): void => { // only what the settings call harmless
    const { at, more } = usedAs(start), called = [path, ...more].join('.'); if (!more.length || LATER.test(more[0]) || !ts.isCallExpression(at.parent) || at.parent.expression !== at || (called in config.effects && !looks(called))) return usesToo(path, n); if (!isHarmless(called) && !looks(called)) note(called, n);
  };
  // `import(p)`, and what that can be
  const loads = left?.loads ?? new Map<string, Loaded[]>(), fileAt = (x: string): ts.Symbol | undefined => { const at = program.getSourceFile(x); return at && checker.getSymbolAtLocation(at); };
  const loadOf = (n: ts.Node): Loaded | undefined => { const l = loads.size ? loads.get(abs(n.getSourceFile().fileName)) : undefined; return l?.find((x) => x.end === n.end && x.at === n.getStart()); };
  // What is taken out of it, if nothing else can be: `(await import(p)).default`, or `const { run } = await import(p)`
  const partsOf = (n: ts.Node): string[] | undefined => {
    let at = up(ts.isCallExpression(n.parent) && n.parent.expression.kind === ts.SyntaxKind.ImportKeyword ? n.parent : n); if (ts.isAwaitExpression(at.parent)) at = up(at.parent);
    const named = (e: ts.Node, deep: boolean): string[] | undefined => {
      const q = e.parent; if (ts.isExpressionStatement(q)) return []; if (ts.isPropertyAccessExpression(q) && q.expression === e) return LATER.test(q.name.text) ? undefined : [q.name.text]; if (ts.isElementAccessExpression(q) && q.expression === e && ts.isStringLiteralLike(q.argumentExpression)) return [q.argumentExpression.text];
      if (!ts.isVariableDeclaration(q) || q.initializer !== e) return undefined; if (ts.isObjectBindingPattern(q.name)) return q.name.elements.every(isNamed) ? q.name.elements.map((x) => ((x.propertyName ?? x.name) as ts.Identifier).text) : undefined; const name = ts.isIdentifier(q.name) ? q.name.text : ''; if (!name || !deep || isExported(q)) return undefined;
      const all: (string[] | undefined)[] = []; walk(q.getSourceFile(), (x) => { if (ts.isIdentifier(x) && x !== q.name && x.text === name && !(ts.isPropertyAccessExpression(x.parent) && x.parent.name === x)) all.push(named(up(x), false)); }); return all.every((x) => !!x) ? all.flat() as string[] : undefined;
    }; return named(at, true);
  }, isExported = (d: ts.VariableDeclaration): boolean => !!(ts.getCombinedModifierFlags(d) & ts.ModifierFlags.Export);
  // Does it load something that is ours? If it isn't one file, it only counts if a name stands there that matters, or if something is taken by a name that isn't known, as in `all[name]` and `Object.values(all)`.
  const couldTake = (f: ts.SourceFile, l: Loaded, isOurs: (s: ts.Symbol) => boolean, parts?: string[]): boolean => {
    const of = l.files.map(fileAt).filter((s): s is ts.Symbol => !!s && isOurs(s)), names = new Set(of.flatMap((s) => checker.getExportsOfModule(s).filter((x) => isOurs(target(x))).map((x) => x.name))); if (!of.length || parts) return !!parts?.some((x) => names.has(x)); if (l.whole) return true;
    let yes = false; walk(f, (n) => { yes ||= ts.isIdentifier(n) || ts.isStringLiteralLike(n) ? names.has(n.text) : ts.isElementAccessExpression(n) ? !ts.isStringLiteralLike(n.argumentExpression) && !ts.isNumericLiteral(n.argumentExpression) && !/^process\b/.test(n.expression.getText(f)) : ts.isCallExpression(n) && /^Object\.(values|entries)$/.test(n.expression.getText(f)); }); return yes;
  };
  const followShared = (n: ts.Node): void => {
    if (ts.isStringLiteralLike(n) && ts.isCallExpression(n.parent) && n.parent.arguments[0] === n) { const s = checker.getSymbolAtLocation(n); if (s && holdsShared(target(s))) stop(`this file has something that ${theEntry} uses, and is loaded while the program runs`, n.parent); }
    if (!ts.isIdentifier(n) || isType(n) || onlyNames(n) || (ts.isParameter(n.parent) && n.parent.name === n) || madeIn.some((m) => inside(n, m))) return; const s = symbolOf(n); if (!s) return;
    const top = up(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n ? n.parent : n), sibling = siblings.get(s), path = shared.get(s) ?? sibling, store = kept.get(s);
    if (path === undefined) {
      if (holdsShared(s) && !(ts.isPropertyAccessExpression(top.parent) && top.parent.expression === top)) stop(`\`${n.text}\` is handed on whole, and has something that ${theEntry} uses`, n);
      if (store !== undefined && !insideOf.some((m) => inside(n, m))) { const called = [n.text, ...usedAs(top).more].join('.'); if (!isHarmless(called)) note(called, n); } return; // what the store keeps in memory
    }
    if (sibling !== undefined) { // also `admin.forget`, if `admin` is in the same file as the store
      if (s.declarations?.some((d) => d.getSourceFile() === n.getSourceFile())) return; const called = [path, ...usedAs(top).more].join('.'); if (isHarmless(called)) return; // how the store itself is made
      if (covered(n)) stop(`the settings don't say what \`${called}\` does: name it in "effects", or in "harmless" if it changes nothing that matters`, n); note(called, n); return;
    }
    if (givers.has(s)) { // `getBank()` gives the store to others, and so can `new Logged()`
      if (covered(n)) stop(`this is \`${path}\` under another name`, n); const call = top.parent; if (!ts.isCallExpression(call) || call.expression !== top) return usesToo(path, n); const at = up(call); return justHarmless(path, n, ts.isAwaitExpression(at.parent) ? up(at.parent) : at);
    }
    if (covered(n)) { if (pathOf(top) !== path) stop(`this is \`${path}\` under another name`, n); return; }
    const { at, more } = usedAs(top), called = [path, ...more].join('.'); if (ts.isCallExpression(at.parent) && at.parent.expression === at) { if (isHarmless(called) || looks(called)) return; if (!(called in config.effects)) { note(called, n); return; } }
    usesToo(path, n);
  };
  // ---- what could be the store ----
  // `const bank = banks.get('a')`: nobody sees here what that is, so whatever has the same `refund` could be the same bank. Not if it is certainly
  // another one: made with `new` or written out here, or got in the same way with something else, as in `banks.get('b')`.
  const fixed = (e: ts.Node): unknown => { const x = strip(e); if (ts.isStringLiteralLike(x) || ts.isNumericLiteral(x)) return x.text; if (x.kind === ts.SyntaxKind.TrueKeyword || x.kind === ts.SyntaxKind.FalseKeyword) return x.kind; return undefined; };
  const differ = (a: ts.Node, b: ts.Node): boolean => {
    const x = strip(a), y = strip(b); if (fixed(x) !== undefined && fixed(y) !== undefined) return fixed(x) !== fixed(y); const env = /^process\.env\.(\w+)$/, [v, w] = [env.exec(x.getText()), env.exec(y.getText())]; if (v && w) return v[1] !== w[1]; // two addresses
    if (ts.isIdentifier(x) && ts.isIdentifier(y)) { const s = symbolOf(x), t = symbolOf(y), made = (z?: ts.Symbol) => !!z?.declarations?.some((d) => ts.isClassDeclaration(d) || (topLevel(d) && constant(z) && !!(d as ts.VariableDeclaration).initializer && ts.isNewExpression(strip((d as ts.VariableDeclaration).initializer!)))); return s !== t && made(s) && made(t); }
    if (!ts.isCallExpression(x) || !ts.isCallExpression(y)) return false; const [f, g] = [strip(x.expression), strip(y.expression)], name = (z: ts.Node) => symbolOf(ts.isPropertyAccessExpression(z) ? z.name : z); if (!name(f) || name(f) !== name(g)) return false;
    // `model('Bank', schema)` makes it, and `model('Bank')` gives the same one: what only one of them is told says nothing
    return x.arguments.some((v, i) => i < y.arguments.length && differ(v, y.arguments[i])) || (ts.isPropertyAccessExpression(f) && ts.isPropertyAccessExpression(g) && differ(f.expression, g.expression));
  };
  const isAnother = (node: ts.Node, u: Unseen, been = new Set<ts.Node>()): boolean => {
    const e = strip(node); if (been.has(e)) return true; been.add(e); const go = (x: ts.Node) => isAnother(x, u, been);
    if (ts.isNewExpression(e) || isBody(e) || ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || e.kind === ts.SyntaxKind.ThisKeyword || e.kind === ts.SyntaxKind.NullKeyword) return true;
    if (ts.isConditionalExpression(e)) return go(e.whenTrue) && go(e.whenFalse); if (ts.isBinaryExpression(e)) return go(e.left) && go(e.right); if (ts.isAwaitExpression(e)) return go(e.expression);
    if (ts.isCallExpression(e)) {
      if (differ(e, u.e)) return true; const b = bodyOf(e.expression); if (!b || ts.isClassLike(b) || b.asteriskToken) return false; if (!ts.isBlock(b.body!)) return go(b.body!);
      let any = false, all = true; own(b.body!, (n) => { if (ts.isReturnStatement(n) && n.expression) { any = true; all &&= go(n.expression); } return false; }); return any && all;
    }
    if (ts.isIdentifier(e)) {
      const s = symbolOf(e), d = s?.declarations?.[0]; if (!s || !d || shared.has(s) || program.isSourceFileDefaultLibrary(d.getSourceFile()) || ts.isClassDeclaration(d) || ts.isFunctionDeclaration(d)) return true; // what is shared is followed by its name
      return ts.isVariableDeclaration(d) && !ts.isForOfStatement(d.parent.parent) && !ts.isForInStatement(d.parent.parent) && !ts.isCatchClause(d.parent) && [...(d.initializer ? [d.initializer] : []), ...newValues(s)].every(go);
    }
    if (ts.isPropertyAccessExpression(e)) { const d = symbolOf(e.name)?.valueDeclaration; return !!d && (ts.isPropertyAssignment(d) ? go(d.initializer) : ts.isShorthandPropertyAssignment(d) && go(d.name)); }
    return false;
  };
  const couldBeIt = (n: ts.Node): void => {
    if (!(ts.isIdentifier(n) || ts.isCallExpression(n) || ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) || isType(n) || onlyNames(n) || ((n.parent as { name?: ts.Node }).name === n && !ts.isShorthandPropertyAssignment(n.parent)) || (ts.isPropertyAssignment(n.parent) && n.parent.name === n) || (ts.isBindingElement(n.parent) && n.parent.propertyName === n) || [...madeIn, ...insideOf.filter((m) => !ts.isSourceFile(m))].some((m) => inside(n, m))) return;
    for (const u of unseen) {
      const same = ts.isCallExpression(n) && ts.isCallExpression(strip(u.e)) && sameCall(n, strip(u.e) as ts.CallExpression); if (!u.method) { if (same && !differ(n, u.e)) mayBe(u, n); continue; }
      if (u.maker && !same) { const at = ts.isPropertyAccessExpression(n.parent) && n.parent.name === n ? n.parent : n, top = up(at); if (ts.isIdentifier(n) && symbolOf(n) === u.maker && !(ts.isCallExpression(top.parent) && top.parent.expression === top)) mayBe(u, n); continue; } // handed on
      const alike = same && !!(n as ts.CallExpression).arguments.length && !differ(n, u.e); // `container.resolve<Stripe>('bank')` is the same one, whatever it is said to be
      const t = checker.getNonNullableType(ts.isIdentifier(n) && ts.isShorthandPropertyAssignment(n.parent) ? checker.getTypeOfSymbol(symbolOf(n)!) : checker.getTypeAtLocation(n)), parts = t.isUnion() ? t.types : [t];
      if (!parts.some((x) => { if (x.flags & ts.TypeFlags.Any) return alike || usedAs(up(n)).more[0] === u.method; const m = checker.getPropertyOfType(x, u.method!); return !!m && (alike || (u.declared.length ? !!m.declarations?.some((d) => u.declared.includes(d)) : x === u.holder) && (checker.isTypeAssignableTo(x, u.holder) || checker.isTypeAssignableTo(u.holder, x))); }) || isAnother(n, u)) continue;
      const at = up(n), start = ts.isAwaitExpression(at.parent) ? up(at.parent) : at, used = usedAs(start), called = [u.p, ...used.more].join('.');
      if (!used.more.length || LATER.test(used.more[0]) || !ts.isCallExpression(used.at.parent) || used.at.parent.expression !== used.at || (called in config.effects && !looks(called))) mayBe(u, n); else if (!isHarmless(called) && !looks(called)) note(called, n);
    }
  };
  const mayBe = (u: Unseen, n: ts.Node) => stop(`this could be the same as \`${u.p}\`, which ${theEntry} uses: the tool can't see what \`${u.e.getText().replace(/\s+/g, ' ').slice(0, 60)}\` (${where(u.e)}) gives`, n);
  // Both call the same function. Of a package without types, only the name is known.
  const sameCall = (a: ts.CallExpression, b: ts.CallExpression): boolean => {
    const at = (c: ts.CallExpression) => { const e = strip(c.expression); return ts.isPropertyAccessExpression(e) ? e.name : e; }, called = (e: ts.Node) => { const d = checker.getSymbolAtLocation(e)?.declarations?.[0]; return d && ts.isImportSpecifier(d) ? (d.propertyName ?? d.name).text : e.getText(); };
    const [x, y] = [at(a), at(b)], [s, t] = [symbolOf(x), symbolOf(y)]; return s?.declarations?.length || t?.declarations?.length ? s === t : called(x) === called(y);
  };
  if (partsOfGiven.size && maker) walk(maker.body!, (n) => {
    const s = (ts.isIdentifier(n) || ts.isStringLiteralLike(n)) && (((ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) || (ts.isElementAccessExpression(n.parent) && n.parent.argumentExpression === n)) ? checker.getSymbolAtLocation(n) : ts.isBindingElement(n.parent) && (n.parent.propertyName ?? n.parent.name) === n ? checker.getPropertyOfType(checker.getTypeAtLocation(n.parent.parent), n.text) : undefined), p = s && partsOfGiven.get(s), holds = s && holdsGiven.get(s);
    if (holds) { const at = up(n.parent); if (ts.isBindingElement(n.parent) || !(ts.isPropertyAccessExpression(at.parent) && at.parent.expression === at)) stop(`\`${holds}\` is in this, and what is done with it here isn't looked at`, n.parent); } if (!p) return;
    let d: ts.Node = n; while (!ts.isVariableDeclaration(d) && d !== maker.body) d = d.parent; const name = ts.isVariableDeclaration(d) ? (ts.isIdentifier(d.name) ? d.name : ts.isBindingElement(n.parent) && ts.isIdentifier(n.parent.name) ? n.parent.name : undefined) : undefined;
    if (!(name?.text === p && atStart(d))) stop(`this is \`${p}\` under another name`, n);
  });
  if (shared.size) for (const f of project) {
    if (loads.has(abs(f.fileName))) walk(f, (n) => { const l = loadOf(n); if (l && couldTake(f, l, holdsShared, partsOf(n))) stop(`this can load a file that has something that ${theEntry} uses`, n); });
    walk(f, (n) => { followShared(n); if (unseen.length) couldBeIt(n); });
  }
  // ---- files that the program doesn't have ----
  // tsconfig.json may leave out a script, and JavaScript. Such a file can import the store as well, and nobody looked at it.
  if ((shared.size || givenCalls.size || ownMemory.size) && config.project) {
    const options = { ...tsconfig.options, allowJs: true }, { made, madeFrom, files } = left!;
    // Whoever calls the function that is given a store has that store. And one with memory of its own must not be called again.
    const memory = ownMemory.size + givenMemory.size > 0, uncalled = memory && !!maker && !usesOf(maker).refs.length; let pays = false, only = false;
    const isRunner = (s: ts.Symbol): boolean => { const d = s.declarations?.[0]; return !!d && [...runners].some((f) => f !== maker && (d === f || (ts.isVariableDeclaration(d) && !!d.initializer && strip(d.initializer) === f) || (ts.isExportAssignment(d) && strip(d.expression) === f))); };
    const isCalled = (s: ts.Symbol): boolean => { const d = s.declarations?.[0]; return (memory || pays) && !!maker && (s === entrySymbol || d === maker || (!!d && ts.isExportAssignment(d) && strip(d.expression) === maker) || isRunner(s)); };
    // the only call is in this file, as in `routes(app, { db, bank })` at the top of `main.js`
    const onlyCall = (f: ts.SourceFile, x: ts.ImportSpecifier | ts.ImportClause, s: ts.Symbol): boolean => {
      if (!uncalled || pays || isRunner(s) || !isCalled(s) || shared.has(s) || sources.has(s) || only || !x.name) return false; const uses: ts.Node[] = []; walk(f, (n) => { if (ts.isIdentifier(n) && n.text === x.name!.text && !onlyNames(n)) uses.push(n); });
      const c = uses[0]?.parent, at = c && ts.isAwaitExpression(c.parent) ? c.parent.parent : c?.parent; if (uses.length !== 1 || !ts.isCallExpression(c) || c.expression !== uses[0] || !ts.isExpressionStatement(at!) || !ts.isSourceFile(at.parent)) return false; return only = true;
    };
    const isOurs = (s: ts.Symbol) => shared.has(s) || sources.has(s) || isCalled(s) || siblings.has(s) || kept.has(s) || holdsShared(s) || (isFile(s) && checker.getExportsOfModule(s).some((x) => siblings.has(target(x)) || kept.has(target(x)) || sources.has(target(x)) || isCalled(target(x))));
    // `getFirestore()` from a package gives the same one to each file that calls it
    const makers = unseen.flatMap((u) => (u.maker ? [{ name: u.maker.name, from: u.e.getSourceFile().statements.flatMap((x) => (ts.isImportDeclaration(x) && ts.isStringLiteral(x.moduleSpecifier) && !x.moduleSpecifier.text.startsWith('.') ? [x.moduleSpecifier.text] : [])) }] : []));
    const look = (name: string, inProgram = false): void => {
      const text = readSource(path.relative(root, name).replace(/\\/g, '/')) ?? ts.sys.readFile(name); if (!text) return; const f = ts.createSourceFile(name, text, ts.ScriptTarget.Latest, true);
      let compiled: string | undefined; const say = (n: ts.Node): never => stop(compiled ? `\`${compiled}\` is made from a file that ${theEntry} uses, and the tool doesn't follow that. Import that file itself, or, if this never runs together with the program, name it in the settings: "ignoreFiles"` : `this file uses something that ${theEntry} uses, and the tool doesn't read it, because tsconfig.json leaves it out. Add it there${/\.[cm]?jsx?$/.test(name) ? ', with "allowJs"' : ''}. ${orIgnore(name)}`, n);
      const from = (spec: ts.Node): { file?: ts.Symbol } => { compiled = undefined; if (!ts.isStringLiteralLike(spec)) return {}; const to = ts.resolveModuleName(spec.text, name, options, ts.sys).resolvedModule?.resolvedFileName, own = madeFrom(spec.text, name, to), at = own && program.getSourceFile(own); if (own && (!to || own !== to)) compiled = spec.text; return at && (compiled || !inProgram) ? { file: checker.getSymbolAtLocation(at) } : {}; };
      const packages = makers.length && !inProgram ? ts.preProcessFile(text, true, true).importedFiles.map((x) => x.fileName) : [], again = new Set(makers.filter((m) => m.from.some((x) => packages.includes(x))).map((m) => m.name));
      pays = false; walk(f, (n) => { if (ts.isCallExpression(n) && givenCalls.has((ts.isPropertyAccessExpression(n.expression) ? n.expression.name : ts.isElementAccessExpression(n.expression) ? n.expression.argumentExpression as ts.StringLiteral : n.expression as ts.Identifier).text)) pays = true; });
      // nothing here says which store it is given: then a file that uses this project, and calls something the same way, can have it
      const blind = inProgram ? [] : givenBy.filter(([name, m]) => !(m in Set.prototype || m in Map.prototype || m in Array.prototype) && ![...sources.values()].includes(name)).map(([, m]) => m);
      if (blind.length && f.statements.some((x) => (ts.isImportDeclaration(x) || ts.isVariableStatement(x)) && ts.preProcessFile(x.getText(), true, true).importedFiles.some((i) => /^\.{1,2}\//.test(i.fileName)))) walk(f, (n) => { if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && blind.includes(n.expression.name.text)) say(n); });
      if (!inProgram && loads.has(name)) walk(f, (n) => { const l = loads.get(name)!.find((x) => x.to === n.end && x.from === n.getStart()); if (l && couldTake(f, l, isOurs, partsOf(n))) say(n); });
      walk(f, (n) => {
        if (ts.isIdentifier(n) && again.has(n.text) && !onlyNames(n)) say(n);
        if (ts.isCallExpression(n) && (n.expression.kind === ts.SyntaxKind.ImportKeyword || (ts.isIdentifier(n.expression) && n.expression.text === 'require')) && n.arguments[0]) { const { file } = from(n.arguments[0]); if (file && isOurs(file)) say(n); }
        if (ts.isImportEqualsDeclaration(n) && ts.isExternalModuleReference(n.moduleReference)) { const { file } = from(n.moduleReference.expression); if (file && isOurs(file) && !n.isTypeOnly) say(n); }
        if (!(ts.isImportDeclaration(n) || ts.isExportDeclaration(n)) || !n.moduleSpecifier) return; const c = ts.isImportDeclaration(n) ? n.importClause : n; if (!c || c.isTypeOnly) return; const { file } = from(n.moduleSpecifier); if (!file) return;
        const names = ts.isImportDeclaration(n) ? n.importClause!.namedBindings : n.exportClause, wanted = [...(ts.isImportDeclaration(n) && n.importClause!.name ? ['default'] : []), ...(names && (ts.isNamedImports(names) || ts.isNamedExports(names)) ? names.elements.filter((x) => !x.isTypeOnly).map((x) => (x.propertyName ?? x.name).text) : [])];
        if ((!names && ts.isExportDeclaration(n)) || (names && (ts.isNamespaceImport(names) || ts.isNamespaceExport(names)))) { if (isOurs(file)) say(n); }
        const one = ts.isImportDeclaration(n) && wanted.length === 1 ? (names && ts.isNamedImports(names) ? names.elements.find((x) => !x.isTypeOnly) : n.importClause) : undefined;
        for (const x of checker.getExportsOfModule(file)) if (wanted.includes(x.name) && isOurs(target(x)) && !(one && onlyCall(f, one, target(x)))) say(n);
      });
    };
    for (const f of files) look(f); if (made.size) for (const f of project) if (!made.has(abs(f.fileName))) look(abs(f.fileName), true);
  }
  if (elsewhere.size) stop(`${theEntry} isn't the only one that uses ${elsewhere.size > 1 ? 'these' : 'this'}: ${[...elsewhere].map(([p, n]) => `\`${p}\` (${where(n)})`).join(', ')}. If ${elsewhere.size > 1 ? 'they change' : 'it changes'} nothing that matters here, say so in the settings: "harmless": ${JSON.stringify([...(config.harmless ?? []), ...elsewhere.keys()])}`, [...elsewhere.values()][0]);
  const itself = plain ? entryName : handlerName; if (itself) for (const f of plain ? readFns : [handler]) walk(f, (n) => { if (ts.isIdentifier(n) && n !== itself && symbolOf(n) === symbolOf(itself)) stop(`${theEntry} calls itself, which is outside the subset`, n); });
  // `again(order)`, which calls the function once more: that runs right here, before this request has remembered anything, and not only where it waits.
  // So from what the function uses, and is given, nothing may lead back to it. `mine`: the function, and what holds the one that was made.
  if (ready) {
    const mine = new Set<ts.Symbol>(), been = new Set<ts.Node>(), add = (n: ts.Node | undefined) => { const s = n && symbolOf(n); if (s) mine.add(s); }, ofEvery = new Set(everyFile), callsOf = (f: ts.Node) => usesOf(f, true).refs.map((r) => callee(r).parent).filter((c): c is ts.CallExpression => ts.isCallExpression(c)), calls = maker ? callsOf(maker) : [];
    if (entrySymbol && !around) mine.add(entrySymbol); add(itself); // to add the routes once more runs none of them
    const holds = (c: ts.Node, been: ts.Node[] = []): void => { // `const refund = make(…)`, also if it is made in a function: `const refund = build(…)`
      let x: ts.Node = c; for (; !ts.isSourceFile(x) && !ts.isFunctionLike(x); x = x.parent) { if (ts.isVariableDeclaration(x)) walk(x.name, (n) => { if (ts.isIdentifier(n)) add(n); }); if (ts.isPropertyDeclaration(x) || ts.isPropertyAssignment(x)) add(x.name); if (ts.isBinaryExpression(x) && x.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && x.operatorToken.kind <= ts.SyntaxKind.LastAssignment) { const to = strip(x.left); add(ts.isPropertyAccessExpression(to) ? to.name : ts.isElementAccessExpression(to) ? to.argumentExpression : to); } }
      if (ts.isSourceFile(x) || been.includes(x)) return; const of = up(x).parent; add((x as ts.FunctionDeclaration).name ?? (ts.isVariableDeclaration(of) ? of.name : undefined)); for (const d of callsOf(x)) holds(d, [...been, x]);
    };
    if (!around) for (const c of calls) holds(c);
    // The file that this type stands for, as of `all` after `import * as all`. TypeScript can add a `default` to it, for a CommonJS file.
    const fileOf = (t: ts.Type): ts.Symbol | undefined => { const d = t.symbol && !isFile(t.symbol) ? t.getProperty('default') : undefined, s = d ? checker.getTypeOfSymbol(d).symbol : t.symbol; return s && isFile(s) ? s : undefined; };
    const { couldRun, takenOut, unseen: byItself, isClear, canBe } = hooks({ checker, program, project: everyFile, symbolOf, strip, up, isType, fileOf, loadAt: (n) => { const l = loadOf(n), parts = l && partsOf(n); return l && { files: l.files.map(fileAt).filter((s) => !!s), ...(parts && { parts }) }; }, hasBody: isBody, entry: [plain ? entryFn : handler, ...(maker ? [maker] : [])] });
    // What belongs to an object of the class is a function of its own here: `shop.on` is `this_on`
    const ownOf = (n: ts.Node, s: ts.Symbol | undefined): ts.Node[] => {
      const t = (n as ts.Identifier).text; if (!turned || !maker || !turned.known.has(t) || !(ts.isPropertyAccessExpression(n.parent) || ts.isElementAccessExpression(n.parent) || ts.isBindingElement(n.parent))) return []; const type = entrySymbol && checker.getDeclaredTypeOfSymbol(entrySymbol), of = checker.getNonNullableType(checker.getTypeAtLocation(ts.isBindingElement(n.parent) ? n.parent.parent : n.parent.expression));
      if (!(of.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) && !(!!type && checker.isTypeAssignableTo(type, of)) && !s?.declarations?.some((d) => ts.isInterfaceDeclaration(d.parent) && d.parent.name.text === config.entry.function && d.getSourceFile() === entryFile)) return []; const own = [`this_${t}`, `this_${t}_`, `this_${t}_set`], found: ts.Node[] = []; walk(maker.body!, (x) => { if ((ts.isFunctionDeclaration(x) || ts.isVariableDeclaration(x)) && x.name && ts.isIdentifier(x.name) && own.includes(x.name.text)) found.push(x); }); return found;
    };
    // `shop.refund`, if that is the method that is proved
    const isMethod = (n: ts.Node): boolean => {
      const t = (n as ts.Identifier).text, p = n.parent, on = ts.isBindingElement(p) && ts.isObjectBindingPattern(p.parent) ? p.parent : ts.isPropertyAccessExpression(p) || ts.isElementAccessExpression(p) ? p.expression : undefined; if (!turned || !entrySymbol || !on || n === on || t !== turned.called.split('.').slice(1).join('.') || isKnown(n)) return false;
      return canBe(checker.getNonNullableType(checker.getTypeAtLocation(on)), checker.getDeclaredTypeOfSymbol(entrySymbol), t);
    };
    // The call that `n` is the name of, or a part of the name, such as `events` and `emit` in `events.emit(order)`: how the settings would call it. Something else can have the same name in
    // another file, or in a function, and that isn't what they mean.
    const calledBy = (n: ts.Node): string | undefined => {
      let x = n; while (ts.isPropertyAccessExpression(x.parent) || ts.isNonNullExpression(x.parent)) x = x.parent; const p = ts.isCallExpression(x.parent) && x.parent.expression === x ? pathOf(x) : undefined; if (!p) return undefined;
      let on = strip(x); while (ts.isPropertyAccessExpression(on)) on = strip(on.expression); const first = checker.resolveName(p.split('.')[0], scope, ts.SymbolFlags.Value, false), s = symbolOf(on); return roots.has(p.split('.')[0]) || (first && s && target(first) === target(s)) ? p : undefined;
    };
    // what the settings explain: a store, and what is harmless. Nothing that is harmless is followed
    const isSaid = (n: ts.Node): boolean => { const p = calledBy(n); return !!p && !!isHarmless(p); }, isKnown = (n: ts.Node): boolean => { const p = calledBy(n); return !!p && (p in config.effects || p in config.paid || !!isHarmless(p)); };
    const isOdd = (n: ts.Node): n is ts.CallExpression | ts.NewExpression => { const e = ts.isCallExpression(n) || ts.isNewExpression(n) ? strip(n.expression) : undefined; return !!e && !(ts.isIdentifier(e) || ts.isPropertyAccessExpression(e) || isBody(e) || ts.isClassExpression(e) || (ts.isElementAccessExpression(e) && ts.isStringLiteralLike(e.argumentExpression)) || e.kind === ts.SyntaxKind.SuperKeyword || e.kind === ts.SyntaxKind.ImportKeyword); };
    // `import * as all from './refund.js'` has the function too, if more is done with it than `all.name`. And so has `await import('./refund.js')`.
    // `every`: nothing is known about what is taken out of it, so an object in there counts too. `parts`: only those names.
    const hasIt = (file: ts.Symbol, on: (f: ts.Node) => void, every = false, parts?: string[], been: ts.Symbol[] = []): boolean => !been.includes(file) && checker.getExportsOfModule(file).filter((x) => !parts || parts.includes(x.name)).map(target).some((x) => mine.has(x) || (isFile(x) ? hasIt(x, on, every, undefined, [...been, file]) : void (x.declarations ?? []).forEach((d) => { if (ofEvery.has(d.getSourceFile()) && (every || ts.isFunctionLike(d))) on(d); })));
    const isWhole = (n: ts.Node, on: (f: ts.Node) => void): boolean => {
      const t = ts.isIdentifier(n) ? fileOf(checker.getTypeAtLocation(n)) : undefined, p = n.parent; if (!t || (ts.isPropertyAccessExpression(p) && p.expression === n) || (ts.isVariableDeclaration(p) && (p.name === n || (ts.isObjectBindingPattern(p.name) && p.name.elements.every(isNamed))))) return false; return hasIt(t, on); // its names are followed on their own
    };
    // `const { refund } = await import('./refund.js')`: that is the function, under a name of its own here
    const isPart = (d: ts.Node, on: (f: ts.Node) => void): boolean => {
      for (let e = d; ts.isBindingElement(e); e = e.parent.parent) {
        const t = ts.isObjectBindingPattern(e.parent) ? checker.getTypeAtLocation(e.parent) : undefined, file = t && fileOf(t); if (!t || !file) continue; const x = isNamed(e) ? t.getProperty(((e.propertyName ?? e.name) as ts.Identifier).text) : undefined, s = x && target(x);
        if (!s || isFile(s) ? hasIt(s ?? file, on) : mine.has(s)) return true; for (const d of s?.declarations ?? []) if (ofEvery.has(d.getSourceFile()) && !ts.isSourceFile(d)) on(d);
      } return false;
    };
    const isLoaded = (n: ts.Node, on: (f: ts.Node) => void): boolean => { const l = loadOf(n); if (!l) return false; const parts = partsOf(n); return l.files.map(fileAt).some((s) => !!s && hasIt(s, on, true, parts)); };
    let by: ts.Node | undefined; const some = (l: ts.Node[]): boolean => l.some((x) => leads(x, x)), isName = (n: ts.Node): boolean => (ts.isIdentifier(n) || ts.isStringLiteralLike(n)) && !isType(n);
    // Everything that `start` uses, and what that uses. `by`: the function that is called without its name on the way there, if there is one
    const leads = (start: ts.Node, called?: ts.Node): boolean => {
      const next: { from: ts.Node; by?: ts.Node }[] = [{ from: start, by: called }], put = new Set([start]), add = (x: ts.Node, by: ts.Node | undefined): void => { if (!been.has(x) && !put.has(x)) { put.add(x); next.push({ from: x, by }); } }; for (const { from, by: via } of next) {
        if (been.has(from)) continue; been.add(from); let yes = false; const then = (l: ts.Node[]): void => { for (const x of l) add(x, x); }, on = (x: ts.Node): void => add(x, via);
        walk(from, (n) => {
          if (yes) return; if (isLoaded(n, on)) { yes = true; return; } if (isOdd(n)) then(couldRun(strip(n.expression))); then(takenOut(n)); if (!isName(n)) return; const s = symbolOf(n); if ((turned && (n as ts.Identifier).text === turned.self) || (s && mine.has(s)) || isMethod(n)) { yes = true; return; } if (isSaid(n)) return;
          const own = ownOf(n, s); if (own.some((d) => (d as ts.FunctionDeclaration).name!.text === turned!.self)) { yes = true; return; } then(own); if (!isKnown(n)) then(couldRun(n)); if (isWhole(n, on)) { yes = true; return; }
          for (const d of s?.declarations ?? []) {
            if (!ofEvery.has(d.getSourceFile()) || ts.isSourceFile(d)) continue; if (isPart(d, on)) { yes = true; return; } let of: ts.Node = d; while (ts.isBindingElement(of) || ts.isBindingName(of)) of = of.parent;
            if (ts.isParameter(of)) { const f = of.parent, i = f.parameters.indexOf(of); if (f !== handler && f !== maker && !isClear(of)) for (const c of callsOf(f)) then(c.arguments.some(ts.isSpreadElement) ? [...c.arguments] : of.dotDotDotToken ? c.arguments.slice(i) : c.arguments.slice(i, i + 1)); } else if (!ts.isTypeElement(of) && (n === from || !inside(n, of))) on(of);
          }
        }); if (yes) { by ??= via; return true; }
      } return false;
    };
    const again = (n: ts.Node) => {
      const on = by && calledBy(n), file = by && path.relative(root, by.getSourceFile().fileName).replace(/\\/g, '/'); // without a function that is only kept somewhere, there is no doubt
      stop(`this can lead to ${theEntry} again${by && by.getSourceFile() !== n.getSourceFile() ? `, by way of ${where(by)}` : ''}, and then it runs once more in the middle of this request${isLeftOut(by) && !isLeftOut(n) ? `. tsconfig.json leaves out ${file}. ${orIgnore(by!.getSourceFile().fileName)}` : on && !(on in config.effects) && !(on in config.paid) ? `. If you know that it never does, say so in the settings: "harmless": ${JSON.stringify([...(config.harmless ?? []), on])}` : ''}`, n);
    };
    for (const f of plain ? readFns : [handler]) ts.forEachChild(f, (part) => walk(part, (n) => { if ((isOdd(n) && some(couldRun(strip(n.expression)))) || some(takenOut(n)) || (isName(n) && n !== itself && leads(n))) again(n); })); for (const n of byItself) if (leads(n)) again(n);
  }
  // nothing that matters was left out, anywhere
  const ofAnother = (n: ts.Node): boolean => { // `s.bank.refund(order)`, where `s` isn't what the function around was given: that `const bank = o.bank` was looked at already
    if (!ts.isPropertyAccessExpression(n.parent) || n.parent.name !== n) return false; let root: ts.Node = n.parent; while (ts.isPropertyAccessExpression(root)) root = strip(root.expression);
    const q = up(n.parent).parent, d = ts.isIdentifier(root) ? symbolOf(root)?.valueDeclaration : undefined; return !(ts.isVariableDeclaration(q) && isConst(q) && d && ts.isParameter(d) && (d.parent === maker || d.parent === around));
  };
  // `Object.assign(parts, { bank: another })`, and `put(parts, 'bank', another)` with a function for any name.
  const inObject = partsOfGiven.size > 0 || Object.keys(config.effects).some((x) => x.split('.').length > 2);
  if (config.byType) for (const f of project) walk(f, (n) => {
    const names = ts.isCallExpression(n) || ts.isElementAccessExpression(n) ? putBy(n) : [], on = names.length ? checker.getTypeAtLocation(ts.isElementAccessExpression(n) ? n.expression : (n as ts.CallExpression).arguments[0]) : undefined;
    if (on && ts.isElementAccessExpression(n) && names.includes(undefined) && inObject) { // `parts[key] = value`
      const q = up(n).parent, v = ts.isBinaryExpression(q) ? checker.getTypeAtLocation(q.right) : undefined, any = (t: ts.Type) => !!(t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.NonPrimitive | ts.TypeFlags.TypeParameter | ts.TypeFlags.IndexedAccess)); if (!v || any(v) || (v.isUnion() ? v.types : [v]).some((x) => [...held.keys()].some((y) => !(x.flags & PLAIN_VALUE) && alike(y, x)))) stop(`this can put another store in the place of the one that ${theEntry} uses`, n);
    }
    if (on) for (const x of held.keys()) { const m = checker.getPropertyOfType(on, x); if ((names.includes(x) || names.includes(undefined)) && (m ? alike(x, checker.getTypeOfSymbol(m)) : names.includes(x) && !!(on.flags & ts.TypeFlags.Any))) stop(`this can put another \`${x}\` in the place of the one that ${theEntry} uses`, n); }
    if (!ts.isCallExpression(n)) return; const d = n.arguments.length > 1 && checker.getResolvedSignature(n)?.declaration; if (!d || !ofProject.has(d.getSourceFile())) return;
    n.arguments.forEach((a, i) => { const t = checker.getTypeAtLocation(a), x = (t.isUnion() ? t.types : [t]).find((y) => y.isStringLiteral() && held.has(y.value)), p = d.parameters[i], q = p && checker.getTypeAtLocation(p); if (x && q && q.flags & (ts.TypeFlags.TypeParameter | ts.TypeFlags.Index)) stop('guarded state is reached by a computed name', a); });
  });
  // `this.seen`, which another class made for itself, isn't the one that was made in here. And what is harmless is so wherever it is called.
  const isFresh = (d: ts.Node | undefined): boolean => { const e = d && (ts.isVariableDeclaration(d) || ts.isPropertyDeclaration(d)) && d.initializer ? strip(d.initializer) : undefined; return !!e && (ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || (ts.isNewExpression(e) && ts.isIdentifier(e.expression) && /^(Set|Map)$/.test(e.expression.text) && !!symbolOf(e.expression)?.declarations?.every((x) => program.isSourceFileDefaultLibrary(x.getSourceFile())))); };
  // `const seen = new Set()` in another function is another one, if it was made right there and never leaves: what is called on it is all that happens with it. If it is given to something, it could be the one after all, and if a function with it in there leaves, it could be what the one is made of. In the request itself, a second one with the same name is refused all the same: that is easily a mistake.
  const staying = new Map<ts.Symbol, boolean>(), SAME = /^(add|set|sort|reverse|fill|copyWithin)$/; // these give back what they are called on, and these don't:
  const OTHER = /^(has|get|delete|clear|keys|values|entries|forEach|push|pop|shift|unshift|splice|slice|concat|join|flat|flatMap|map|filter|some|every|find|findIndex|findLast|findLastIndex|includes|indexOf|lastIndexOf|reduce|reduceRight|at)$/;
  const AT_ONCE = /^(forEach|map|filter|some|every|find|findIndex|findLast|findLastIndex|reduce|reduceRight|flatMap|sort|toSorted|then|catch|finally)$/; // these call what they are given, and don't keep it
  const stays = (s: ts.Symbol | undefined): boolean => {
    const d = s?.declarations?.[0]; if (!s || !d || !ts.isVariableDeclaration(d) || !ts.isIdentifier(d.name) || s.declarations!.length > 1 || shared.has(s) || !isConst(d) || !isFresh(d)) return false; const before = staying.get(s); if (before !== undefined) return before; let yes = true;
    let home: ts.Node = d; while (!ts.isSourceFile(home) && !ts.isFunctionLike(home)) home = home.parent; if (ts.isSourceFile(home)) yes = false; walk(d.initializer!, (n) => { if (n.kind === ts.SyntaxKind.ThisKeyword || n.kind === ts.SyntaxKind.SuperKeyword) yes = false; });
    walk(d.getSourceFile(), (n) => {
      if (!yes || !ts.isIdentifier(n) || n.text !== s.name || n === d.name || isType(n)) return; const p = n.parent; if (ts.isExportSpecifier(p) || ts.isShorthandPropertyAssignment(p)) { yes = false; return; } if (symbolOf(n) !== s) return;
      for (let x: ts.Node = n; x !== home; x = x.parent) if (ts.isClassLike(x) || ts.isFunctionLike(x)) { const c = up(x).parent; if (!ts.isCallExpression(c) || !ts.isPropertyAccessExpression(c.expression) || !AT_ONCE.test(c.expression.name.text) || !symbolOf(c.expression.name)?.declarations?.every((y) => program.isSourceFileDefaultLibrary(y.getSourceFile()))) { yes = false; return; } }
      const at = up(n), q = at.parent; if (ts.isSpreadElement(q) || (ts.isForOfStatement(q) && q.expression === at)) return; if (!(ts.isPropertyAccessExpression(q) || ts.isElementAccessExpression(q)) || q.expression !== at) { yes = false; return; }
      const c = up(q).parent, o = strip(d.initializer!); if (!ts.isCallExpression(c) || c.expression !== up(q)) { if (ts.isPropertyAccessExpression(q) ? !/^(size|length)$/.test(q.name.text) : !ts.isArrayLiteralExpression(o)) yes = false; return; }
      const does = ts.isPropertyAccessExpression(q) ? q.name.text : ''; if (ts.isObjectLiteralExpression(o) ? !o.properties.some((m) => m.name && ts.isIdentifier(m.name) && m.name.text === does && (ts.isMethodDeclaration(m) || (ts.isPropertyAssignment(m) && isBody(strip(m.initializer))))) : !OTHER.test(does) && !(SAME.test(does) && ts.isExpressionStatement(up(c).parent))) { yes = false; return; } // `seen.forEach((x, y, all) => …)` gives it on as well
      if (c.arguments.some((a) => checker.getTypeAtLocation(a).getCallSignatures().some((g) => g.parameters.length > 2 || g.parameters.some((x) => x.valueDeclaration && ts.isParameter(x.valueDeclaration) && !!x.valueDeclaration.dotDotDotToken)))) yes = false;
    }); staying.set(s, yes); return yes;
  };
  const setLater = new Set<ts.Symbol>(); if (turned) for (const f of project) walk(f, (n) => { const s = ts.isIdentifier(n) && ((ts.isPropertyAccessExpression(n.parent) && isWritten(n.parent)) || isWritten(n)) ? symbolOf(n) : undefined; if (s) setLater.add(s); });
  const isOthers = (n: ts.Identifier): boolean => {
    if (!turned || changesAny || changing.has(n.text)) return false; const stores = Object.keys(config.effects).map((p) => p.split('.')).filter((p) => p.length === 2 && bothNames(p[0]).includes(n.text)).map((p) => p[0]), at = up(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n ? n.parent : n).parent, s = symbolOf(n), d = s?.declarations?.[0]; if (!stores.length) return false;
    if (ts.isPropertyAccessExpression(at) && ts.isCallExpression(up(at).parent) && (up(at).parent as ts.CallExpression).expression === up(at) && stores.every((x) => bothNames(x).some((y) => isHarmless(`${y}.${at.name.text}`) || looks(`${y}.${at.name.text}`)))) return true;
    return !!d && ts.isPropertyDeclaration(d) && isFresh(d) && !setLater.has(s!) && stores.every((x) => { const o = checker.resolveName(x, scope, ts.SymbolFlags.Value, false); return !!o && !!maker && inside(o.declarations![0], maker) && isFresh(o.declarations![0]) && constant(o); });
  };
  // `isRefunded(order)`, which only looks, isn't a part of what the request does, unless the request calls it.
  const inRequest = (n: ts.Node): boolean => [handler, ...[...made.keys(), ...pures.keys()].map((s) => fns.get(s))].some((f) => !!f && inside(n, f));
  const onlyLooks = (s: ts.Symbol, been = new Set<ts.Symbol>()): boolean => been.has(s) || (!!been.add(s) && !!fns.get(s)?.body && effectsIn(fns.get(s)!.body!).every((x) => (ts.isCallExpression(x) ? looks(pathOf(x.expression)!) : onlyLooks(symbolOf(x)!, been))));
  let count = 0;
  for (const { fileName: file } of shared.size ? project : all.map((f) => program.getSourceFile(f)!)) walk(program.getSourceFile(file)!, (n) => {
    if (isOption(n) && isWritten(n)) stop('this changes an option, and the claim is about one that stays the same', n);
    if (ts.isCallExpression(n)) { const p = pathOf(n.expression); if (p && (p in config.effects || p in config.paid) && covered(n) && (!looks(p) || inRequest(n))) { count++; if (!seen.has(n)) { if (around) usesToo(p, n); stop('this touches guarded state and was not translated', n); } } }
    if (ts.isIdentifier(n) && !isDeclName(n)) {
      const s = symbolOf(n); if (s && relevant.has(s) && fns.has(s) && (inRequest(n) || !onlyLooks(s))) { count++; if (!seen.has(n)) stop(`\`${n.text}\` is used here and was not translated`, n); }
      if (n.text in config.guarded && !isType(n) && !(shared.size && (onlyNames(n) || (s && (shared.has(s) || siblings.has(s) || isFile(s))))) && !(ts.isPropertyAccessExpression(n.parent) && covered(n) && pathOf(n.parent) !== undefined && Object.keys(config.effects).some((x) => x === pathOf(n.parent) || x.startsWith(pathOf(n.parent) + '.'))) && (config.byType ? (plain || !covered(n) || ofAnother(n)) && !namesOnly(n) : abs(config.guarded[n.text]) !== file) && !(ts.isPropertyAssignment(n.parent) && n.parent.name === n) && !handedOver(n) && couldBe(n) && !isOthers(n) && !(config.byType && !covered(n) && !inRequest(n) && stays(s))) stop(config.byType ? `\`${n.text}\` could be the one that ${theEntry} uses, and what is done with it here isn't in the claim` : `\`${n.text}\` is used in a place that isn't covered`, n);
    }
    if (ts.isIdentifier(n) && (n.text === 'eval' || n.text === 'Function') && !ts.isTypeReferenceNode(n.parent) && (symbolOf(n)?.declarations ?? []).every((d) => program.isSourceFileDefaultLibrary(d.getSourceFile()))) stop(`this can run code that is only a text here. If it never runs together with the program, such as a test, name its file or folder in the settings: "ignoreFiles": ${JSON.stringify([...(config.ignoreFiles ?? []), path.relative(root, n.getSourceFile().fileName).replace(/\\/g, '/')])}`, n);
    if (ts.isStringLiteral(n) && n.text in config.guarded && ts.isElementAccessExpression(n.parent)) stop('guarded state is reached by a computed name', n);
    if (ts.isElementAccessExpression(n) && !ts.isNumericLiteral(n.argumentExpression) && holders.test(checker.typeToString(checker.getTypeAtLocation(n.expression)))) stop('a computed name on something that holds guarded state', n);
    if (ts.isPropertyAccessExpression(n) || (ts.isIdentifier(n) && !isDeclName(n) && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) && !(ts.isPropertyAssignment(n.parent) && n.parent.name === n))) {
      if (!covered(n) || !ts.isExpression(n) || ts.isTypeElement(n.parent) || isType(n)) return; let up: ts.Node = n; while (ts.isParenthesizedExpression(up.parent) || ts.isNonNullExpression(up.parent) || ts.isAsExpression(up.parent)) up = up.parent;
      const p = pathOf(n), q = up.parent; if (!p) return; const tested = (x: ts.Node): boolean => ts.isPrefixUnaryExpression(x.parent) || (ts.isConditionalExpression(x.parent) && x.parent.condition === x) || (ts.isIfStatement(x.parent) && x.parent.expression === x);
      const isWhole = ready ? ts.isIdentifier(n) && fromEntry(n) && !SIMPLE_TYPES.has(typeAt(n)) && !Object.keys(config.effects).some((x) => x === p || x.slice(0, x.lastIndexOf('.')) === p) : p in config.options;
      if (ready && fromEntry(n) && ts.isVariableDeclaration(q) && atStart(q) && ts.isObjectBindingPattern(q.name) && q.name.elements.every((x) => ts.isIdentifier(x.name) && !x.dotDotDotToken && (SIMPLE_TYPES.has(typeAt(x.name)) || !Object.keys(config.effects).some((y) => y.startsWith(`${p}.`))))) return; // `const { limit, bank } = o`: see `partsOfGiven`
      if (isWhole && around && !Object.keys(config.effects).some((x) => x.startsWith(`${p}.`)) && !holdsGiven.has(symbolOf(n)!)) return; // such as `app`: the store isn't in there
      if (isWhole && !ts.isPropertyAccessExpression(q) && !(ready && ts.isCallExpression(q) && q.expression === up)) stop(`\`${p}\` is passed on whole, so the tool can't see what is done with it`, n);
      if (ts.isPropertyAccessExpression(n)) { const on = pathOf(n.expression); if (on && Object.keys(config.effects).some((x) => x.slice(0, x.lastIndexOf('.')) === on) && (on.includes('.') || !SIMPLE_TYPES.has(typeAt(n))) && !isGuardedPath(p) && !(p in config.paid) && !config.harmless?.includes(p)) { if (!ready) unsaid.add(p); else stop(`the settings don't say what \`${p}\` does: name it in "effects", or in "harmless" if it changes nothing that matters`, n); } }
      if (ts.isPropertyAccessExpression(q) && q.expression === up) return;
      const callee = ts.isCallExpression(q) && q.expression === up;
      if (p in config.paid && !callee && !tested(up) && !(ts.isVariableDeclaration(q) && isConst(q))) stop('a paid call is handed on, so the tool can\'t follow it', n);
      if (!(p in config.paid) && isGuardedPath(p) && !callee) { // what holds the state may go to a function of this program: every file is searched for the guarded names
        const holds = Object.keys(config.effects).filter((x) => x.startsWith(p + '.')).every((x) => x.slice(p.length + 1).split('.')[0] in config.guarded); if (ready || !(ts.isCallExpression(q) && holds && p.split('.').length === 2)) stop('guarded state is handed on, so the tool can\'t follow it', n); }
    }
  });
  // each way of asking sends one request, and the client doesn't try again by itself
  for (const [p, { made }] of Object.entries(config.paid)) {
    const [file, name] = made.split(':'), f = source(file).statements.find((s): s is ts.FunctionDeclaration => ts.isFunctionDeclaration(s) && s.name?.text === name) ?? stop(`no ${name} in ${file}`), sends: ts.Node[] = [];
    walk(f, (n) => { if (sending(n)) sends.push(n); if (ts.isIterationStatement(n, false) && own(n, (x) => sending(x))) stop(`${p} asks in a loop`, n); });
    if (sends.length !== 1) stop(`${p} should send exactly one request, and ${name} has ${sends.length}`, f);
  }
  for (const file of all) walk(program.getSourceFile(file)!, (n) => {
    if (sending(n) && !Object.values(config.paid).some(({ made }) => { const [f, name] = made.split(':'); return source(f).fileName === file && source(f).statements.some((s) => ts.isFunctionDeclaration(s) && s.name?.text === name && inside(n, s)); })) stop('a paid request is sent outside the functions that are counted', n);
    if (ts.isNewExpression(n) && config.client && n.expression.getText() === config.client.name && !new RegExp(config.client.needs).test(n.getText())) stop(config.client.otherwise, n);
  });
  if (ready) for (const p of Object.keys(config.effects)) if (![...seen].some((n) => ts.isCallExpression(n) && pathOf(n.expression) === p)) stop(`nothing in ${theEntry} calls \`${p}\`, which the settings name${turned?.known.has(p.split('.')[0]) ? `. In a class that is \`this.${p}\`` : ''}`, entryFn);
  report.push(`${count} places touch guarded state, and all are translated`, ...(unsaid.size ? [`not in "effects" or "harmless", so taken as changing nothing: ${[...unsaid].join(', ')}`] : []), `functions: ${[...[...made.values()].map((f) => f.name), 'the request handler'].join(', ')}`, `worked out exactly: ${[...pures.values()].map((f) => f.name).concat([...consts.keys()]).join(', ')}`);
  const lean = `/-\nMade by awaitproof from ${config.files.join(' and ')}. Don't change it by hand.\n\`Prog.run\`, \`Prog.awaitAny\` and \`Prog.anyOf\` stand for code that doesn't touch guarded state: they can give back anything.\n-/\nimport ${config.import}\nset_option autoImplicit false\nset_option linter.unusedVariables false\nnamespace ${config.namespace}\nopen Awaitproof${ready ? ` Awaitproof.Claims Awaitproof.Claims.${ready.lean}\n\n/-- What is set once, and stays the same. -/\nstructure Options where${optionFields()}` : ''}\n\n${defs.join('\n\n')}\n\nend ${config.namespace}\n`;
  const places = [...seen].flatMap((n) => { const call = ts.isCallExpression(n) ? pathOf(n.expression) : undefined; return call !== undefined && call in config.effects ? [{ call, at: where(n) }] : []; });
  const isList = (t: ts.Type): boolean => /^(Weak)?(Set|Map)$|^Array$/.test(t.symbol?.name ?? '') && !!t.symbol.declarations?.some((d) => program.isSourceFileDefaultLibrary(d.getSourceFile()));
  // `claims.take(order)`, where `take` is a function of the project: does it remember in such a list, or in a `let`, and call nothing that could reach further, such as a database?
  // What `names` of `e` can stand for: functions, if all of them can be seen. `real ?? new Mem()` can be each of the two, and so can what two places give.
  const valuesOf = (e: ts.Node | undefined, names: string[], depth = 0): ts.Node[] | undefined => {
    const x = e && strip(e); if (!x || depth > 20) return undefined; const each = (l: readonly (ts.Node | undefined)[], rest = names): ts.Node[] | undefined => { const all = l.map((y) => valuesOf(y, rest, depth + 1)); return all.length && all.every((y) => !!y) ? (all as ts.Node[][]).flat() : undefined; }; if (!names.length && isBody(x)) return [x];
    if (ts.isConditionalExpression(x)) return each([x.whenTrue, x.whenFalse]); if (ts.isBinaryExpression(x) && /^(\?\?|\|\|)$/.test(x.operatorToken.getText())) return each([x.left, x.right]); if (ts.isAwaitExpression(x)) return each([x.expression]);
    if (ts.isIdentifier(x)) { const d = symbolOf(x)?.declarations?.[0]; if (!d) return undefined; if (ts.isFunctionDeclaration(d)) return names.length ? undefined : [d]; if (ts.isVariableDeclaration(d) && ts.isIdentifier(d.name) && isConst(d)) return each([d.initializer]); const g = partGiven(d); if (!g || g.or) return undefined; return each(usesOf(g.param.parent).refs.map((r) => callee(r).parent).filter(ts.isCallExpression).map((c) => c.arguments[g.param.parent.parameters.indexOf(g.param)]), [...g.at, ...names]); }
    if (ts.isPropertyAccessExpression(x)) return each([x.expression], [x.name.text, ...names]); if (!names.length) return undefined;
    if (ts.isObjectLiteralExpression(x)) { const m = x.properties.find((y) => y.name && (y.name as ts.Identifier).text === names[0]); return !m ? undefined : ts.isPropertyAssignment(m) ? each([m.initializer], names.slice(1)) : ts.isShorthandPropertyAssignment(m) ? each([m.name], names.slice(1)) : names.length === 1 && isBody(m) ? [m] : undefined; }
    if (ts.isNewExpression(x)) { const m = checker.getPropertyOfType(checker.getTypeAtLocation(x), names[0])?.declarations?.[0]; return !m ? undefined : names.length === 1 && isBody(m) ? [m] : ts.isPropertyDeclaration(m) ? each([m.initializer], names.slice(1)) : undefined; }
    if (ts.isCallExpression(x)) { const f = bodyOf(x.expression), b = f && !ts.isClassLike(f) ? f.body : undefined, back: (ts.Node | undefined)[] = []; if (b && !ts.isBlock(b)) back.push(b); else if (b) own(b, (n) => { if (ts.isReturnStatement(n)) back.push(n.expression); return false; }); return each(back); } return undefined;
  };
  // What a function of JavaScript, the browser or Node.js does stays in this process: it writes on the screen, waits, or works something out. Not with a file, the network, or what a browser keeps.
  const INSIDE = /^(Console|Crypto|SubtleCrypto|Performance|(set|clear)(Timeout|Interval|Immediate)|queueMicrotask|structuredClone|atob|btoa|URL|URLSearchParams|Text(En|De)coder|Abort(Controller|Signal)|DOMException)$/, MODULES = /^(assert|assert\/strict|async_hooks|buffer|buffer\.buffer|console|crypto|os|path|perf_hooks|querystring|string_decoder|timers|timers\/promises|url|util|web-globals\/(abortcontroller|crypto|domexception))$/;
  const staysInside = (d: ts.Node): boolean => {
    const { fileName } = d.getSourceFile(), at = /\/node_modules\/@types\/node\/(?:ts[\d.]+\/)?(.+)\.d\.ts$/.exec(fileName)?.[1]; if (at && MODULES.test(at)) return true; if (!at && !program.isSourceFileDefaultLibrary(d.getSourceFile())) return false; if (!at && !/\/lib\.(dom|webworker|scripthost)[^/]*$/.test(fileName)) return true;
    for (let x = d; !ts.isSourceFile(x); x = x.parent) if (ts.isFunctionDeclaration(x) || ts.isInterfaceDeclaration(x) || ts.isVariableDeclaration(x) || ts.isClassDeclaration(x)) return INSIDE.test(x.name?.getText() ?? ''); return false;
  };
  const onlyRemembers = (f: ts.Node, been = new Set<ts.Node>()): boolean | undefined => { // nothing if it does neither
    if (been.has(f)) return undefined; been.add(f); let yes = false, further = false; const own = (d: ts.Node) => inside(d, f) && !ts.isPropertyDeclaration(d), follow = (b: ts.Node): void => { const r = onlyRemembers(b, been); if (r === false) further = true; else if (r) yes = true; };
    walk(f, (n) => {
      const calls = ts.isTaggedTemplateExpression(n) ? n.tag : ts.isCallExpression(n) || ts.isNewExpression(n) ? n.expression : undefined; if (calls) { const d = checker.getResolvedSignature(n as ts.CallLikeExpression)?.declaration, b = bodyOf(calls) ?? (d && isBody(d) ? d : undefined); if (b) follow(b); else if (!d || !staysInside(d)) further = true; }
      if ((ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) && isWritten(n)) { let x: ts.Node = n; while (ts.isPropertyAccessExpression(x) || ts.isElementAccessExpression(x)) x = strip(x.expression); const d = ts.isIdentifier(x) ? symbolOf(x)?.declarations?.[0] : undefined; if (d && !ofProject.has(d.getSourceFile())) further = true; } // `localStorage[order] = …`
      const d = (ts.isIdentifier(n) || ts.isPrivateIdentifier(n)) && !isType(n) ? symbolOf(n)?.declarations?.[0] : undefined; if (!d || own(d)) return; if (isBody(d)) follow(d); // also `setTimeout(save, 10)`
      if (!(ts.isVariableDeclaration(d) || ts.isPropertyDeclaration(d) || (ts.isParameter(d) && ts.isParameterPropertyDeclaration(d, d.parent)))) return; if (d.initializer && isBody(strip(d.initializer))) follow(strip(d.initializer));
      const at = ts.isPropertyAccessExpression(n.parent) && n.parent.name === n ? n.parent : n; if (isList(checker.getTypeAtLocation(at)) || isWritten(at) || (ts.isElementAccessExpression(at.parent) && at.parent.expression === at && isWritten(at.parent))) yes = true;
    }); return further ? false : yes || undefined;
  };
  // `seen` in `seen.has(order)` is a `Set`, a `Map` or a list: only this one process has it
  const inMemory = !ready ? [] : [...new Set(Object.entries(config.effects).filter(([, role]) => !/^(send|sendFor|pay)$/.test(role)).map(([p]) => p.split('.')).filter((all) => {
    const first = checker.resolveName(all[0], scope, ts.SymbolFlags.Value, false), d = first && target(first).declarations?.[0], can = d && !ts.isFunctionDeclaration(d) ? valuesOf((d as { name?: ts.Node }).name, all.slice(1)) : d && [d]; if (can?.every((f) => onlyRemembers(f))) return true; const parts = all.slice(0, -1);
    const s = parts.length ? checker.resolveName(parts[0], scope, ts.SymbolFlags.Value, false) : undefined; let t = s && checker.getTypeOfSymbolAtLocation(target(s), scope); for (const n of parts.slice(1)) { const m = t && checker.getPropertyOfType(t, n); t = m && checker.getTypeOfSymbolAtLocation(m, scope); }
    return !!t && isList(t);
  }).map((all) => (all.length > 1 ? all.slice(0, -1) : all).join('.')))];
  return { lean, report, places, inMemory, theorem: theorem && `open Awaitproof.Claims in\ntheorem holds (o : ${config.namespace}.Options) : ${theorem} := by prove_claim` };
}

if (process.argv[1] && import.meta.filename === path.resolve(process.argv[1])) {
  const configPath = path.resolve(process.argv[2]);
  try {
    const { lean, report } = translate(configPath); fs.writeFileSync(path.resolve(path.dirname(configPath), settings(configPath).out), lean); console.log(report.join('\n'));
  } catch (e) { try { fs.rmSync(path.resolve(path.dirname(configPath), settings(configPath).out), { force: true }); } catch (x) { if (!(x instanceof Refused)) throw e; } if (!(e instanceof Refused)) throw e; console.error('REFUSED ' + e.message); process.exit(1); } // an old translation must not stay and look like this one
}
