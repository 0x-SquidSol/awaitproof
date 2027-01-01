// A class is the same as a function that is given what the constructor is given, and gives back the method: `new Shop(db, bank)` and then `shop.refund(order)` is
// `Shop(db, bank)` and then a call of what that gave. So this writes the class down as such a function, and `overlapping.ts` reads that: what it knows about a
// store that is given, and about who else has it, is then true for a class as well. `this.db` is called `this_db` in there.
//
// Nothing is written to the disk. What can't be written down exactly like this is refused.
import path from 'node:path';
import ts from 'typescript';

/** `files`: the texts that take the place of those on the disk, by their path. `from`: where in the entry's file something stood before. `self`: what the method is called in there, and `called` in the settings. `known`: what the class has. */
export type Turned = { files: Map<string, string>; file: string; from: (at: number) => number; self: string; called: string; known: Set<string> };
type Ask = { program: ts.Program; project: ts.SourceFile[]; file: ts.SourceFile; root: string; entry: string; effects: string[]; harmless: string[]; stop: (why: string, n?: ts.Node) => never };

/** What `this.db.claim` in the settings is called in the function, and the other way round. */
export const inFunction = (p: string): string => p.replace(/^this\.#/, 'this_$').replace(/^this\./, 'this_');
export const inClass = (text: string): string => text.replace(/\bthis_\$(?=\w)/g, 'this.#').replace(/\bthis_(?=[\w$])/g, 'this.');
/** The class at the top of this file that `Shop.refund` or `Shop` is about. */
export const classIn = (file: ts.SourceFile, entry: string): ts.ClassDeclaration | undefined => file.statements.find((s): s is ts.ClassDeclaration => ts.isClassDeclaration(s) && !!s.name && s.name.text === entry.split('.')[0]);

type Method = ts.MethodDeclaration | ts.AccessorDeclaration;
const walk = (n: ts.Node, f: (n: ts.Node) => void): void => { f(n); ts.forEachChild(n, (c) => walk(c, f)); };
const has = (n: ts.Node, k: ts.ModifierFlags) => !!(ts.getCombinedModifierFlags(n as ts.Declaration) & k), HIDDEN = ts.ModifierFlags.Private | ts.ModifierFlags.Protected;
const bare = (e: ts.Node): ts.Node => (ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isNonNullExpression(e) || ts.isSatisfiesExpression(e) || ts.isTypeAssertionExpression(e) ? bare(e.expression) : e);
const nameOf = (n: ts.Node | undefined): string | undefined => (n && (ts.isIdentifier(n) || ts.isPrivateIdentifier(n) || ts.isStringLiteralLike(n)) ? n.text : undefined);
const local = (name: string) => inFunction(`this.${name}`);

export function asFunction({ program, project, file, root, entry, effects, harmless, stop }: Ask): Turned {
  const checker = program.getTypeChecker(), cls = classIn(file, entry)!, name = cls.name!.text, method = entry.split('.').slice(1).join('.'), text = file.text;
  const symbolOf = (n: ts.Node): ts.Symbol | undefined => { const s = ts.isIdentifier(n) && ts.isShorthandPropertyAssignment(n.parent) ? checker.getShorthandAssignmentValueSymbol(n.parent) : checker.getSymbolAtLocation(n); return s && s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s; };
  const self = checker.getSymbolAtLocation(cls.name!)!, members = cls.members.filter((m) => !ts.isSemicolonClassElement(m));
  const isOpen = (m: ts.ClassElement) => (ts.isMethodDeclaration(m) && !!m.body) || (ts.isPropertyDeclaration(m) && !!m.initializer && ts.isArrowFunction(bare(m.initializer)));
  const entries = members.filter((m) => isOpen(m) && nameOf(m.name) === method), it = entries[0];
  if (!it) { const all = members.filter((m) => isOpen(m) && !has(m, HIDDEN) && !ts.isPrivateIdentifier(m.name!)).map((m) => `${name}.${m.name!.getText()}`); return stop(method ? `there is no method ${method} in the class ${name}${all.length ? `, only ${all.join(', ')}` : ''}` : `${name} is a class, so name the method as well${all.length ? `: ${all.join(' or ')}` : ''}`, cls); }

  // ---- what such a function can't say ----
  const no = (what: string, n: ts.Node) => stop(`${what}, and the tool doesn't know that in a class yet`, n);
  if (self.declarations!.length > 1) no(`${name} is declared more than once`, cls); if (has(cls, ts.ModifierFlags.Abstract | ts.ModifierFlags.Ambient)) no(`${name} is only a part of a class`, cls);
  for (const h of cls.heritageClauses ?? []) if (h.token === ts.SyntaxKind.ExtendsKeyword) no(`${name} extends another class`, h);
  walk(cls, (n) => { if (ts.isDecorator(n)) no('this is a decorator', n); if (ts.isIdentifier(n) && n.text === 'arguments' && ts.isExpression(n) && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)) no('this uses `arguments`', n); });
  for (const m of members) {
    if (ts.isIndexSignatureDeclaration(m)) continue; if (ts.isClassStaticBlockDeclaration(m) || has(m, ts.ModifierFlags.Static)) return no('this is `static`', m);
    if (!ts.isConstructorDeclaration(m) && nameOf(m.name) === undefined) no('this has a name that is worked out', m); if (ts.isAutoAccessorPropertyDeclaration(m)) no('this is an `accessor`', m);
    if (!ts.isPropertyDeclaration(m) && !(m as Method).body) no('this is there more than once', m);
  }
  const fields = members.filter(ts.isPropertyDeclaration), methods = members.filter(ts.isMethodDeclaration), getters = members.filter(ts.isGetAccessor), setters = members.filter(ts.isSetAccessor), maker = members.find(ts.isConstructorDeclaration);
  const given = (maker?.parameters ?? []).filter((p) => ts.isParameterPropertyDeclaration(p, p.parent)), known = new Set([...fields, ...methods, ...getters, ...setters, ...given].map((m) => nameOf(m.name)!));
  if (/\bthis_/.test(text)) stop('a name here starts with `this_`, which the tool uses itself', file); if (known.size < fields.length + methods.length + given.length) no('two things have the same name', cls);
  // `this` is always the object itself, and only to get one thing of it: then it is a name like any other
  const uses: { name: string; n: ts.PropertyAccessExpression }[] = [], owner = (n: ts.Node): ts.Node => { let x = n.parent; while (x.parent !== cls && (ts.isArrowFunction(x) || !(ts.isFunctionLike(x) || ts.isClassLike(x)))) x = x.parent; return x; };
  const binds = (s: ts.Node): boolean => ts.isExpressionStatement(s) && s.parent === maker?.body && new RegExp(`^this\\.([\\w$]+) = this\\.\\1\\.bind\\(this\\);?$`).test(s.getText()); // `this.refund = this.refund.bind(this)`
  walk(cls, (n) => {
    if (ts.isThisTypeNode(n)) no('`this` is a type here', n); if (n.kind !== ts.SyntaxKind.ThisKeyword || binds(n.parent.parent) || binds(n.parent.parent.parent) || binds(n.parent.parent.parent.parent)) return; const at = n.parent;
    if (owner(n).parent !== cls) no('`this` stands in a function or a class of its own', n); if (!ts.isPropertyAccessExpression(at) || at.expression !== n || at.questionDotToken) return stop('the whole object is used here, and the tool can\'t see what is done with it: use its parts, as in `this.db`', n);
    if (!known.has(at.name.text)) no(`${name} doesn't say what \`this.${at.name.text}\` is`, at); uses.push({ name: at.name.text, n: at });
  });
  const isSet = (n: ts.Node): boolean => { const p = n.parent, K = ts.SyntaxKind; return ts.isBinaryExpression(p) ? p.left === n && p.operatorToken.kind >= K.FirstAssignment && p.operatorToken.kind <= K.LastAssignment : ((ts.isPrefixUnaryExpression(p) || ts.isPostfixUnaryExpression(p)) && (p.operator === K.PlusPlusToken || p.operator === K.MinusMinusToken)) || ts.isDeleteExpression(p)
    || ((ts.isForOfStatement(p) || ts.isForInStatement(p)) && p.initializer === n) || ((ts.isParenthesizedExpression(p) || ts.isAsExpression(p) || ts.isNonNullExpression(p) || ts.isSatisfiesExpression(p) || ts.isArrayLiteralExpression(p) || ts.isSpreadElement(p) || ts.isSpreadAssignment(p) || ts.isObjectLiteralExpression(p) || (ts.isPropertyAssignment(p) && p.initializer === n)) && isSet(p)); };
  const sets = (f: string) => uses.filter((u) => u.name === f && isSet(u.n));
  for (const s of setters) for (const u of sets(nameOf(s.name)!)) no('this runs a `set`', u.n); for (const m of [...methods, ...getters]) for (const u of sets(nameOf(m.name)!)) no(`\`${u.name}\` gets another value`, u.n);
  if (maker) walk(maker.body!, (n) => { if (ts.isReturnStatement(n)) { let x = n.parent; while (!ts.isFunctionLike(x)) x = x.parent; if (x === maker) no('the constructor gives something back', n); } });

  // What the constructor calls `bank` is another one than `bank` in a method, and in a function it would be the same.
  const inMaker = new Set<string>(); if (maker) walk(maker, (n) => { if ((ts.isVariableDeclaration(n) || ts.isParameter(n) || ts.isBindingElement(n) || ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n)) && n.name && ts.isIdentifier(n.name)) inMaker.add(n.name.text); });
  for (const m of members) if (m !== maker) walk(m, (n) => { if (!ts.isIdentifier(n) || !inMaker.has(n.text) || (ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)) return; const d = symbolOf(n)?.declarations?.[0]; if (d && !(d.getSourceFile() === file && d.pos >= cls.pos && d.end <= cls.end)) no(`\`${n.text}\` is something else in the constructor`, n); });
  // A method that is taken out of its object can be called for another one: `shop.refund.call(other)`. An arrow function can't, and one that is bound.
  const fixed = (n: string) => !methods.some((m) => nameOf(m.name) === n) || !!maker?.body?.statements.some((s) => binds(s) && s.getText().startsWith(`this.${n} `)), outer = (n: ts.Node): ts.Node => (ts.isParenthesizedExpression(n.parent) || ts.isNonNullExpression(n.parent) ? outer(n.parent) : n);
  const isCalled = (n: ts.PropertyAccessExpression | ts.ElementAccessExpression): boolean => { const at = outer(n), p = at.parent; return (ts.isCallExpression(p) && p.expression === at) || (ts.isPropertyAccessExpression(p) && p.name.text === 'bind' && ts.isCallExpression(p.parent) && p.parent.expression === p && p.parent.arguments[0]?.getText() === n.expression.getText() && ts.isIdentifier(n.expression)); };
  const taken = (n: ts.Node, t: string) => stop(`\`${t}\` is taken out of its object here, and can be called for another one. Call it on the object, as in \`shop.${t}(…)\`, or make it an arrow function: \`${t} = async (…) => {…}\``, n);

  // ---- who else can call it ----
  // A class that is made by `new Shop(…)` and nothing else: nobody extends it, hands it on, or changes it.
  const made: { n: ts.NewExpression; of: ts.SourceFile }[] = [], typed = (n: ts.Node): boolean => ts.isPartOfTypeNode(n) || ts.isTypeQueryNode(n.parent) || (ts.isQualifiedName(n.parent) && typed(n.parent));
  for (const of of project) walk(of, (n) => {
    if (!ts.isIdentifier(n) || n === cls.name || symbolOf(n) !== self || typed(n)) return; const p = n.parent; if (ts.isImportSpecifier(p) || ts.isExportSpecifier(p) || ts.isImportClause(p) || ts.isExportAssignment(p)) return;
    const on = ts.isPropertyAccessExpression(p) && p.name === n ? p : n; if (ts.isNewExpression(on.parent) && on.parent.expression === on) { made.push({ n: on.parent, of }); return; }
    stop(ts.isHeritageClause(on.parent.parent) ? `another class extends ${name}, and can do something else` : `${name} itself is used here, and the tool can't see what is done with it. It only follows \`new ${name}(…)\``, n);
  });
  // The methods that do something that counts, also by way of another one. Only the one that the claim is about may be called from outside.
  // It counts to touch the store in any way, such as `this.bank!.refund(o)`, unless the settings say that exactly this is harmless.
  const stores = new Set(effects.filter((e) => e.startsWith('this.')).map((e) => e.split('.')[1])), roots = new Set(effects.filter((e) => !e.startsWith('this.')).map((e) => e.split('.')[0])), ours = new Set<ts.Declaration>(), hidden = new Set<string>(), doing = new Map<string, string>();
  const touched = (n: ts.Node, at: string): string | undefined => { for (let x = n; ;) { if (harmless.includes(at)) return; const p = x.parent; if (bare(p) !== p && bare(p) === bare(x)) x = p; else if (ts.isPropertyAccessExpression(p) && p.expression === x) { at += `.${p.name.text}`; x = p; } else return at; } };
  const does = (m: ts.Node, been = new Set<ts.Node>()): string | undefined => {
    if (been.has(m)) return; been.add(m); let yes: string | undefined;
    walk(m, (n) => {
      if (yes !== undefined) return; if (n.kind === ts.SyntaxKind.ThisKeyword && ts.isPropertyAccessExpression(n.parent)) { const { text } = n.parent.name; yes = doing.get(text) ?? (stores.has(text) ? touched(n.parent, `this.${text}`) : undefined); return; }
      if (!ts.isIdentifier(n) || (ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) || ts.isPartOfTypeNode(n)) return; if (roots.has(n.text)) { yes = touched(n, n.text); return; }
      for (const d of symbolOf(n)?.declarations ?? []) if (project.includes(d.getSourceFile()) && (ts.isFunctionDeclaration(d) || ts.isVariableDeclaration(d))) yes ??= does(d, been);
    }); return yes;
  };
  for (let size = -1; size !== doing.size;) { size = doing.size; for (const m of [...methods, ...getters, ...setters, ...fields]) { const n = nameOf(m.name)!, what = m === it || doing.has(n) || stores.has(n) ? undefined : does(m); if (what !== undefined) doing.set(n, what); } }
  for (const m of [...methods, ...getters, ...setters, ...fields, ...given]) {
    const n = nameOf(m.name)!, what = doing.get(n); if (what === undefined && !stores.has(n)) continue; ours.add(m); if (what === undefined) continue; hidden.add(n); if (has(m, HIDDEN) || ts.isPrivateIdentifier(m.name!)) continue;
    stop(what.includes('.', what.startsWith('this.') ? 5 : 0) && !effects.includes(what) ? `the settings don't say what \`${what}\` does: name it in "effects", or in "harmless" if it changes nothing that matters` : `others can call \`${n}\` too, and what it does isn't in the claim. If only ${name} uses it, make it \`private\``, m);
  }
  for (const u of uses) if ((u.name === method || doing.has(u.name)) && !fixed(u.name) && !isCalled(u.n)) taken(u.n, u.name);
  // what the method uses of the object, also by way of another one
  const used = new Set([method]); for (const x of used) for (const m of members) if (nameOf(m.name) === x) for (const u of uses) if (u.n.pos >= m.pos && u.n.end <= m.end) used.add(u.name);
  // Nobody else gets at those, or changes them: not by name, and not by first calling the object something else, `any` for example.
  const shop = checker.getDeclaredTypeOfSymbol(self), loose = (t: ts.Type) => !!(t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)), isOurs = (s: ts.Symbol | undefined) => !!s?.declarations?.some((d) => ours.has(d));
  const isOne = (t: ts.Type): boolean => { const of = checker.getBaseConstraintOfType(t) ?? t; return of.isUnionOrIntersection() ? of.types.some(isOne) : of.symbol === self; }, shows = (t: ts.Type) => [...hidden].some((n) => { const s = checker.getPropertyOfType(t, n); return s && !isOurs(s); });
  const couldBe = (t: ts.Type) => loose(t) || isOne(t) || !!cls.typeParameters || checker.isTypeAssignableTo(shop, checker.getNonNullableType(checker.getBaseConstraintOfType(t) ?? t));
  const foreign = (n: ts.Node) => { const c = ts.isCallExpression(n.parent) || ts.isNewExpression(n.parent) ? checker.getResolvedSignature(n.parent)?.declaration?.getSourceFile() : undefined; return !!c && !project.includes(c); };
  for (const of of project) walk(of, (n) => {
    const p = n.parent, t = nameOf(n);
    if (t !== undefined) {
      const on = ts.isPropertyAccessExpression(p) && p.name === n ? p : ts.isElementAccessExpression(p) && p.argumentExpression === n ? p : undefined, part = ts.isBindingElement(p) && ts.isObjectBindingPattern(p.parent) && (p.propertyName ?? p.name) === n ? p.parent : (ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) && p.name === n && isSet(p.parent) ? p.parent : undefined;
      if ((on && on.expression.kind !== ts.SyntaxKind.ThisKeyword) || part) { // `this.pay` is known already
        const of = checker.getTypeAtLocation(on?.expression ?? part!);
        if (isOurs(on && symbolOf(n)) || isOurs(checker.getPropertyOfType(checker.getNonNullableType(of), t)) || (hidden.has(t) && (loose(of) || part?.kind === ts.SyntaxKind.ObjectLiteralExpression))) stop(`\`${t}\` belongs to ${name}, and what is done with it here isn't in the claim`, n);
        if (isOne(of) && /^(constructor|__proto__)$/.test(t)) stop(`this can be anything of ${name}`, n); if (used.has(t) && on && isSet(on) && couldBe(of)) stop(`\`${t}\` gets another value here, and ${entry} uses it`, n);
        if (t === method && !fixed(t) && (part || !isCalled(on!)) && couldBe(of)) taken(n, t);
      }
    }
    if (ts.isElementAccessExpression(n) && isOne(checker.getTypeAtLocation(n.expression)) && !ts.isStringLiteralLike(n.argumentExpression)) stop(`this can be anything of ${name}`, n);
    if (!ts.isExpression(n) || ts.isPartOfTypeNode(n) || n.kind === ts.SyntaxKind.ThisKeyword) return; const from = checker.getTypeAtLocation(n), one = isOne(from);
    if ((ts.isCallExpression(p) || ts.isNewExpression(p)) && p.expression !== n && /^(Object|Reflect|Proxy)\b/.test(p.expression.getText()) && (one || (!loose(from) && [...used].some((x) => checker.getPropertyOfType(from, x)) && couldBe(from)))) stop(`this can change what is in an object of ${name}`, n);
    if (!one && !(hidden.size && loose(from))) return; const said = ts.isAsExpression(p) || ts.isTypeAssertionExpression(p) ? checker.getTypeAtLocation(p) : checker.getContextualType(n); if (!said || (one && isOne(said))) return;
    if (shows(said) || (one && loose(said) && !foreign(n))) stop(`an object of ${name} is called something else here, and then the tool can't see what is done with it`, n);
  });

  // ---- writing it down ----
  type Edit = { at: number; end: number; text: string };
  const edits: Edit[] = [], out: string[] = [], marks: { at: number; from: number; same: boolean }[] = []; let size = 0;
  const say = (t: string, from: number, same = false): void => { if (!t) return; marks.push({ at: size, from, same }); out.push(t); size += t.length; };
  const copy = (at: number, end: number): void => { for (const e of edits.filter((x) => x.at >= at && x.end <= end).sort((a, b) => a.at - b.at || a.end - b.end)) { if (e.at < at) continue; say(text.slice(at, e.at), at, true); say(e.text, e.at); at = e.end; } say(text.slice(at, end), at, true); };
  for (const { n, of } of made) if (of === file) edits.push({ at: n.getStart(), end: n.expression.getStart(), text: '' }, ...(n.arguments ? [] : [{ at: n.end, end: n.end, text: '()' }]));
  for (const u of uses) edits.push({ at: u.n.getStart(), end: u.n.end, text: `${local(u.name)}${getters.some((g) => nameOf(g.name) === u.name) ? '_()' : ''}` });
  // A field is the same as what it is given, if nothing else is ever put into it: `constructor(private db)`, or `this.db = db` and no other.
  const renamed = new Map<ts.Symbol, string>(), gone = new Set<ts.Node>(), first = new Map<string, ts.ExpressionStatement>(), owned = (s: ts.Symbol | undefined): ts.Node | undefined => { let d: ts.Node | undefined = s?.declarations?.[0]; while (d && (ts.isBindingElement(d) || ts.isBindingName(d))) d = d.parent; return d && ts.isParameter(d) && d.parent === maker ? d : undefined; };
  for (const p of given) renamed.set(checker.getSymbolsOfParameterPropertyDeclaration(p, nameOf(p.name)!).find((x) => !(x.flags & ts.SymbolFlags.Property))!, local(nameOf(p.name)!));
  for (const s of maker?.body?.statements ?? []) {
    if (binds(s)) { gone.add(s); continue; } const e = ts.isExpressionStatement(s) && ts.isBinaryExpression(s.expression) && s.expression.operatorToken.kind === ts.SyntaxKind.EqualsToken ? s.expression : undefined, to = e && uses.find((u) => u.n === e.left)?.name; if (!e || !to) continue;
    const f = fields.find((x) => nameOf(x.name) === to); if (!f || f.initializer || sets(to).length !== 1) continue; const v = bare(e.right), t = ts.isIdentifier(v) ? symbolOf(v) : undefined;
    let changed = false; if (t) walk(maker!, (n) => { if (ts.isIdentifier(n) && symbolOf(n) === t && isSet(n)) changed = true; }); if (t && owned(t) && !renamed.has(t) && !changed && v === e.right) { renamed.set(t, local(to)); gone.add(s); } else first.set(to, s as ts.ExpressionStatement);
  }
  if (maker) walk(maker, (n) => {
    if (!ts.isIdentifier(n)) return; const p = n.parent, s = symbolOf(n), to = ts.isParameter(p) && p.name === n && given.includes(p) ? local(n.text) : s && renamed.get(s); if (!to) return; if (ts.isPropertyAccessExpression(p) && p.name === n) return; if (ts.isBindingElement(p) && p.propertyName === n) return;
    edits.push({ at: n.getStart(), end: n.end, text: ts.isShorthandPropertyAssignment(p) || (ts.isBindingElement(p) && !p.propertyName && ts.isObjectBindingPattern(p.parent)) ? `${n.text}: ${to}` : to });
  });

  const at = cls.getStart(), head = `${has(cls, ts.ModifierFlags.Export) ? 'export ' : ''}${has(cls, ts.ModifierFlags.Default) ? 'default ' : ''}`, generic = cls.typeParameters ? text.slice(cls.typeParameters.pos - 1, text.indexOf('>', cls.typeParameters.end) + 1) : '', same = cls.typeParameters ? `<${cls.typeParameters.map((t) => t.name.text).join(', ')}>` : '';
  const isAsync = (m: ts.Node) => has(m, ts.ModifierFlags.Async), list = (m: ts.SignatureDeclaration): void => { say('(', m.getStart()); m.parameters.forEach((p, i) => { if (i) say(', ', p.getStart()); copy((p.dotDotDotToken ?? p.name).getStart(), p.end); }); say(')', m.getStart()); };
  const types = (m: ts.SignatureDeclaration): void => { if (m.typeParameters) { say('<', m.getStart()); copy(m.typeParameters.pos, m.typeParameters.end); say('>', m.getStart()); } }, gives = (m: ts.SignatureDeclaration): void => { if (m.type) { say(': ', m.type.getStart()); copy(m.type.getStart(), m.type.end); } };
  copy(0, at); say(`${head}function ${name}${generic}`, at); if (maker) list(maker); else say('()', at); say(`: ${name}${same} {\n`, at);
  for (const f of fields) {
    const n = nameOf(f.name)!; if (f === it || first.has(n) || [...renamed.values()].includes(local(n))) continue; const from = f.getStart();
    say(`${sets(n).length || !f.initializer ? 'let' : 'const'} ${local(n)}`, from); if (f.type) { say(': ', from); copy(f.type.getStart(), f.type.end); } if (f.initializer) { say(' = ', from); copy(f.initializer.getStart(), f.initializer.end); } say(';\n', from);
  }
  for (const s of maker?.body?.statements ?? []) {
    const f = [...first].find(([, x]) => x === s)?.[0]; if (gone.has(s)) continue; if (f === undefined) { copy(s.getStart(), s.end); say('\n', s.end); continue; }
    const type = fields.find((x) => nameOf(x.name) === f)!.type; say(`const ${local(f)}`, s.getStart()); if (type) { say(': ', s.getStart()); copy(type.getStart(), type.end); } say(' = ', s.getStart()); copy((s as ts.ExpressionStatement & { expression: ts.BinaryExpression }).expression.right.getStart(), s.end); say(';\n', s.end);
  }
  for (const m of [...methods, ...getters, ...setters]) {
    if (m === it) continue; say(`${isAsync(m) ? 'async ' : ''}function${ts.isMethodDeclaration(m) && m.asteriskToken ? '*' : ''} ${local(nameOf(m.name)!)}${ts.isMethodDeclaration(m) ? '' : ts.isGetAccessor(m) ? '_' : '_set'}`, m.getStart()); types(m); list(m); gives(m); say(' ', m.body!.getStart()); copy(m.body!.getStart(), m.body!.end); say('\n', m.end);
  }
  if (ts.isMethodDeclaration(it)) { if (it.asteriskToken) no('this is a generator', it); say(`return (${isAsync(it) ? 'async ' : ''}`, it.getStart()); types(it); list(it); gives(it); say(' => ', it.body!.getStart()); copy(it.body!.getStart(), it.body!.end); }
  else { const f = bare((it as ts.PropertyDeclaration).initializer!); if (sets(method).length) no(`\`${method}\` gets another value`, it); say('return (', it.getStart()); copy(f.getStart(), f.end); }
  // what others see of an object of this class
  const open = (t: ts.TypeNode | undefined) => (t && !/\bthis\b/.test(t.getText()) ? t.getText().replace(/\s+/g, ' ') : 'any');
  say(`) as never;\n}\n${head}interface ${name}${generic} { ${[...fields.map((f) => [f, open(f.type)] as const), ...given.map((p) => [p, open(p.type)] as const), ...getters.map((g) => [g, open(g.type)] as const), ...methods.map((m) => [m, `(...a: any[]) => ${m.typeParameters ? 'any' : open(m.type)}`] as const)].filter(([m]) => !ts.isPrivateIdentifier(m.name!)).map(([m, t]) => `${m.name!.getText()}: ${t}; `).join('')}}`, cls.end - 1);
  copy(cls.end, text.length);

  const key = (f: ts.SourceFile) => path.relative(root, f.fileName).replace(/\\/g, '/'), files = new Map([[key(file), out.join('')]]);
  for (const of of new Set(made.map((m) => m.of))) if (of !== file) {
    let t = of.text; for (const { n } of made.filter((m) => m.of === of).sort((a, b) => b.n.getStart() - a.n.getStart())) { const a = n.getStart(), b = n.expression.getStart(); t = `${t.slice(0, a)}${' '.repeat(b - a)}${t.slice(b, n.end)}${n.arguments ? '' : '()'}${t.slice(n.end)}`; } files.set(key(of), t); // the same place for everything in it
  }
  const wrong = (f: string, t: string) => (ts.createSourceFile(f, t, ts.ScriptTarget.Latest) as unknown as { parseDiagnostics: readonly unknown[] }).parseDiagnostics.length;
  for (const [f, t] of files) if (wrong(f, t) > wrong(f, program.getSourceFile(path.resolve(root, f).replace(/\\/g, '/'))!.text)) stop(`the tool can't write ${name} down as a function`, cls);
  return { files, file: key(file), self: local(method), called: entry, known, from: (n) => { let m = marks[0]; for (const x of marks) { if (x.at > n) break; m = x; } return m.same ? m.from + n - m.at : m.from; } };
}
