// A class is the same as a function that is given what the constructor is given, and gives back the method: `new Shop(db, bank)` and then `shop.refund(order)` is
// `Shop(db, bank)` and then a call of what that gave. So this writes the class down as such a function, and `overlapping.ts` reads that: what it knows about a
// store that is given, and about who else has it, is then true for a class as well. `this.db` is called `this_db` in there.
//
// Nothing is written to the disk. What can't be written down exactly like this is refused.
import path from 'node:path';
import ts from 'typescript';

/** `files`: the texts that take the place of those on the disk, by their path. `from`: where in the entry's file something stood before. `self`: what the method is called in there, and `called` in the settings. `known`: what the class has. */
export type Turned = { files: Map<string, string>; file: string; from: (at: number) => number; self: string; called: string; known: Set<string> };
type Ask = { program: ts.Program; project: ts.SourceFile[]; others: ts.SourceFile[]; file: ts.SourceFile; root: string; entry: string; effects: string[]; looks: string[]; harmless: string[]; isGlobal: (name: string) => boolean; stop: (why: string, n?: ts.Node) => never };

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

/** `x instanceof Shop` only asks, and `Shop.name` is a text: nothing is done there with the class, or the function, that `n` names. */
export const onlyAsks = (n: ts.Node): boolean => {
  const on = ts.isPropertyAccessExpression(n.parent) && n.parent.name === n ? n.parent : n, p = on.parent; return (ts.isBinaryExpression(p) && p.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword && p.right === on) || (ts.isPropertyAccessExpression(p) && p.expression === on && p.name.text === 'name');
};

/** Why this method can't be checked, whatever the settings say, and where. `init` looks at this before it asks anything. */
export function unfit(a: Pick<Ask, 'program' | 'project' | 'file' | 'root' | 'entry'>): { why: string; n: ts.Node } | undefined {
  const found: { why: string; n: ts.Node }[] = [], stopped = new Error(); try { asFunction({ ...a, others: [], effects: [], looks: [], harmless: [], isGlobal: () => false, stop: (why, n) => { found.push({ why, n: n ?? a.file }); throw stopped; } }); } catch (e) { if (e !== stopped) throw e; } return found[0];
}

export function asFunction({ program, project, others, file, root, entry, effects, looks, harmless, isGlobal, stop }: Ask): Turned {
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
  { const all = [...[...fields, ...methods, ...given].map((m) => local(nameOf(m.name)!)), ...getters.map((m) => `${local(nameOf(m.name)!)}_`), ...setters.map((m) => `${local(nameOf(m.name)!)}_set`)]; if (new Set(all).size < all.length || [...known].some((n) => n.startsWith('$'))) no('two things have nearly the same name, or one starts with `$`', cls); }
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
  // Files that only use the program (`others`) can make one for themselves, such as a test. What they do with one is looked at below.
  const every = [...project, ...others], made: { n: ts.NewExpression; of: ts.SourceFile }[] = [], typed = (n: ts.Node): boolean => ts.isPartOfTypeNode(n) || ts.isTypeQueryNode(n.parent) || (ts.isQualifiedName(n.parent) && typed(n.parent));
  for (const of of every) walk(of, (n) => {
    if (!ts.isIdentifier(n) || n === cls.name || symbolOf(n) !== self || typed(n)) return; const p = n.parent; if (ts.isImportSpecifier(p) || ts.isExportSpecifier(p) || ts.isImportClause(p) || ts.isExportAssignment(p)) return;
    const on = ts.isPropertyAccessExpression(p) && p.name === n ? p : n; if (ts.isNewExpression(on.parent) && on.parent.expression === on) { made.push({ n: on.parent, of }); return; }
    if (onlyAsks(n)) return;
    stop(ts.isHeritageClause(on.parent.parent) ? `another class extends ${name}, and can do something else` : `${name} itself is used here, and the tool can't see what is done with it. It only follows \`new ${name}(…)\``, n);
  });
  // The methods that do something that counts, also by way of another one. Only the one that the claim is about may be called from outside.
  // It counts to touch the store in any way, such as `this.bank!.refund(o)`, unless the settings say that exactly this is harmless. To call what only looks doesn't count.
  const stores = new Set(effects.filter((e) => e.startsWith('this.')).map((e) => e.split('.')[1])), roots = new Set(effects.filter((e) => !e.startsWith('this.')).map((e) => e.split('.')[0])), ours = new Set<ts.Declaration>(), hidden = new Set<string>(), doing = new Map<string, string>();
  const touched = (n: ts.Node, at: string): string | undefined => { for (let x = n; ;) { const p = x.parent; if (harmless.includes(at) || (looks.includes(at) && ts.isCallExpression(outer(x).parent) && (outer(x).parent as ts.CallExpression).expression === outer(x))) return; if (bare(p) !== p && bare(p) === bare(x)) x = p; else if (ts.isPropertyAccessExpression(p) && p.expression === x) { at += `.${p.name.text}`; x = p; } else return at; } };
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
  const shop = checker.getDeclaredTypeOfSymbol(self), F = ts.TypeFlags, loose = (t: ts.Type) => !!(t.flags & (F.Any | F.Unknown)), isOurs = (s: ts.Symbol | undefined) => !!s?.declarations?.some((d) => ours.has(d)), based = (t: ts.Type) => checker.getBaseConstraintOfType(t) ?? t, outside = (d: ts.Node | undefined) => !!d && !every.includes(d.getSourceFile());
  const isOne = (t: ts.Type): boolean => { const of = based(t); return of.isUnionOrIntersection() ? of.types.some(isOne) : of.symbol === self; }, shows = (t: ts.Type) => [...hidden].some((n) => { const s = checker.getPropertyOfType(t, n); return s && !isOurs(s); });
  const couldBe = (t: ts.Type) => loose(t) || isOne(t) || !!cls.typeParameters || checker.isTypeAssignableTo(shop, checker.getNonNullableType(based(t)));
  // Nor do they take it apart without a name, as `Object.values(x)`, `{ ...x }` and `x[key]` do. There, `x` must not be one of these objects, whatever its type says. So it is followed
  // to where it comes from: `mayBeOne`.
  const vague = (t: ts.Type): boolean => { const of = checker.getNonNullableType(based(t)), by = of.getStringIndexType(); return couldBe(of) || (!!by && loose(by)) || (of.isUnion() && of.types.some(vague)); };
  // Is one of them in there? With `orAny`, also something that could be anything. What a package says about its own types can't name one, so there only what is put into them counts, as in
  // `Box<Shop>`. Types can go on without an end, and then the answer is `unsure`: the one that is safe where it is asked.
  const never = [new Set<ts.Type>(), new Set<ts.Type>()]; let extended = false;
  const containing = (of: ts.Type, orAny = false, unsure = true): boolean => {
    const no = never[orAny ? 1 : 0], been = new Set([of]), add = (t: ts.Type | undefined) => void (t && been.add(t)); for (const t of been) {
      if (isOne(t) || (orAny && loose(t))) return true; if (been.size > 2000) return unsure; if (no.has(t) || !(t.flags & (F.Object | F.Union | F.Intersection))) continue; if (t.isUnionOrIntersection()) { t.types.forEach(add); continue; }
      const kind = (t as ts.ObjectType).objectFlags, O = ts.ObjectFlags, by = (t.aliasSymbol ?? t.symbol)?.declarations, named = !!by?.length && (!!t.aliasSymbol || !!(kind & (O.Reference | O.ClassOrInterface))) && by.every(outside); if (kind & O.Reference) checker.getTypeArguments(t as ts.TypeReference).forEach(add);
      if (named) { t.aliasTypeArguments?.forEach(add); if (!orAny && !extended) continue; } for (const c of t.getCallSignatures()) add(c.getReturnType()); for (const x of checker.getIndexInfosOfType(t)) add(x.type);
      if (!(t.symbol && program.isSourceFileDefaultLibrary(t.symbol.declarations?.[0]?.getSourceFile() ?? file) && !(kind & O.Mapped))) for (const x of t.getProperties()) add(checker.getTypeOfSymbol(x));
    }
    for (const t of been) no.add(t); return false;
  };
  // `declare module 'express' { interface Request { shop: Shop } }`: then it can be in a type of a package after all
  for (const f of every) walk(f, (n) => { if (!extended && ts.isInterfaceDeclaration(n) && ts.isModuleBlock(n.parent) && symbolOf(n.name)?.declarations?.some(outside) && n.members.some((m) => containing(checker.getTypeAtLocation(m)))) extended = true; }); never[0].clear();
  const typeAt = (n: ts.Node) => checker.getTypeAtLocation(n), calls = new Map<ts.Symbol, ts.Node[]>(); for (const of of every) walk(of, (n) => { const s = ts.isIdentifier(n) && !ts.isPartOfTypeNode(n) ? symbolOf(n) : undefined; if (s) calls.set(s, [...(calls.get(s) ?? []), n]); });
  const plain = (n: ts.Node): ts.Node => (ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n) || ts.isSatisfiesExpression(n) || ts.isTypeAssertionExpression(n) || ts.isAwaitExpression(n) ? plain(n.expression) : n);
  // The name of a function of `Object`, `Reflect`, `JSON` or `Proxy` itself, however it is called
  const library = (n: ts.Node, of: RegExp): string | undefined => { if (!ts.isCallExpression(n) && !ts.isNewExpression(n)) return undefined; const d = checker.getResolvedSignature(n)?.declaration; return d && program.isSourceFileDefaultLibrary(d.getSourceFile()) && [d.parent, d.parent?.parent].some((x) => of.test((x as { name?: ts.Node } | undefined)?.name?.getText() ?? '')) ? (d as { name?: ts.Node }).name?.getText() ?? 'new' : undefined; };
  // `away`: one of them was given to a package, or to a function that isn't seen here, or thrown, or put where no type says what it is. Then it can come back from there as anything.
  // `lies`: what one of them was called though it isn't that, as in `shop as unknown as Record<string, Set<string>>`. A type like that says nothing anymore.
  let away = false; const lies: ts.Type[] = [], asked = new Set<ts.Node>(), within = new Set<ts.Node>(), fresh = (): void => { asked.clear(); within.clear(); };
  const isLie = (t: ts.Type): boolean => { const of = checker.getNonNullableType(based(t)); return !!(of.flags & (F.Object | F.Union | F.Intersection)) && lies.some((l) => checker.isTypeAssignableTo(l, of) || checker.isTypeAssignableTo(of, l)); };
  const isList = (n: ts.Node): n is ts.ObjectLiteralExpression | ts.ArrayLiteralExpression => ts.isObjectLiteralExpression(n) || ts.isArrayLiteralExpression(n);
  const mayBeOne = (e: ts.Node): boolean => { // is it one of them?
    const x = plain(e), t = typeAt(x); if (isOne(t) || isOne(typeAt(e))) return true; if ((!vague(t) && !isLie(t) && !isLie(typeAt(e))) || asked.has(x)) return false; asked.add(x); return mayCome(x, mayBeOne);
  };
  const mayHold = (e: ts.Node): boolean => { // is one of them in there? For `x.it`, where it doesn't say what `it` is
    const x = plain(e), t = typeAt(x); if (away || isOne(t)) return true; if (within.has(x)) return false; within.add(x);
    if (ts.isArrayLiteralExpression(x)) return x.elements.some((q) => mayHold(ts.isSpreadElement(q) ? q.expression : q));
    if (ts.isObjectLiteralExpression(x)) return x.properties.some((q) => (ts.isPropertyAssignment(q) ? mayHold(q.initializer) : ts.isShorthandPropertyAssignment(q) ? mayHold(q.name) : ts.isSpreadAssignment(q) ? mayHold(q.expression) : ts.isMethodDeclaration(q) ? containing(typeAt(q), true) : true));
    if (loose(t) || ts.isCallExpression(x)) return mayCome(x, mayHold); if (!(t.flags & (F.Object | F.Union | F.Intersection | F.TypeParameter | F.NonPrimitive))) return false; if ((ts.isIdentifier(x) || ts.isPropertyAccessExpression(x)) && outside(symbolOf(ts.isIdentifier(x) ? x : x.name)?.declarations?.[0])) return false; return isLie(t) || containing(t) || (containing(t, true) && mayCome(x, mayHold));
  };
  const isMap = (t: ts.Type) => /^(Weak)?(Map|Set)$/.test(t.symbol?.name ?? '') && outside(t.symbol.declarations?.[0]); // what is put into one of these is given to a function that isn't seen here
  const mayCome = (x: ts.Node, ask: (e: ts.Node) => boolean): boolean => { // the same for what it was made from
    if (isList(x) || ts.isFunctionLike(x) || ts.isLiteralExpression(x)) return false; if (ts.isConditionalExpression(x)) return ask(x.whenTrue) || ask(x.whenFalse); if (ts.isBinaryExpression(x)) return ask(x.left) || ask(x.right);
    if (ts.isNewExpression(x)) return outside(checker.getResolvedSignature(x)?.declaration) ? away : ask === mayHold ? containing(typeAt(x), true) : isOne(typeAt(x));
    if (ts.isCallExpression(x)) {
      const on = ts.isPropertyAccessExpression(x.expression) ? x.expression.expression : undefined, d = checker.getResolvedSignature(x)?.declaration as ts.FunctionLikeDeclaration | undefined; if (on && loose(typeAt(on))) return mayHold(on);
      if (d && outside(d)) return away || (!!on && program.isSourceFileDefaultLibrary(d.getSourceFile()) && !library(x, /^JSON$/) && !/^(json|text|formData)$/.test(d.name?.getText() ?? '') && (isMap(typeAt(on)) ? containing(typeAt(on)) : mayHold(on) || x.arguments.some((a) => mayHold(ts.isSpreadElement(a) ? a.expression : a)))); // also `Object.values(x)`
      if (!d?.body) return true; if (!ts.isBlock(d.body)) return ask(d.body); let yes = false; walk(d.body, (n) => { if ((ts.isReturnStatement(n) && n.expression && ask(n.expression)) || (ts.isYieldExpression(n) && n.expression && mayHold(n.expression))) yes = true; }); return yes;
    }
    if (ts.isPropertyAccessExpression(x) || ts.isElementAccessExpression(x)) { if (loose(typeAt(x.expression))) return mayHold(x.expression); return outside(ts.isPropertyAccessExpression(x) ? symbolOf(x.name)?.declarations?.[0] : undefined) ? away : true; }
    const s = ts.isIdentifier(x) ? symbolOf(x) : undefined, d = s?.declarations?.[0]; if (ts.isIdentifier(x) && !d) return away || isGlobal(x.text); /* nobody declares it, such as `process` without its types, or `shop` after `globalThis.shop = shop` */ if (!s || !d) return true; let of: ts.Node = d; while (ts.isBindingElement(of) || ts.isBindingName(of)) of = of.parent; if (outside(d)) return away; const uses = calls.get(s) ?? [];
    if (ts.isVariableDeclaration(of)) { if (ts.isCatchClause(of.parent)) return away; if (ts.isForOfStatement(of.parent.parent)) return mayHold(of.parent.parent.expression); if (!of.initializer || uses.some((n) => isSet(n) && n !== d && (n.parent as { name?: ts.Node }).name !== n)) return true; if (of !== d) return mayHold(of.initializer); return ask(of.initializer); }
    if (!ts.isParameter(of) || of.dotDotDotToken) return true; const f = of.parent, i = f.parameters.indexOf(of), at = f.parent, fromList = (c: ts.Node): boolean | undefined => { // `list.map((x) => …)`, and `list.map(f)`
      const g = ts.isCallExpression(c) && ts.isPropertyAccessExpression(c.expression) && outside(checker.getResolvedSignature(c)?.declaration) && program.isSourceFileDefaultLibrary(checker.getResolvedSignature(c)!.declaration!.getSourceFile()) ? c.expression.expression : undefined; return g && (mayHold(g) || (c as ts.CallExpression).arguments.some((a) => !typeAt(a).getCallSignatures().length && mayHold(a)));
    };
    const listed = ts.isCallExpression(at) && at.arguments.includes(f as ts.Expression) ? fromList(at) : undefined; if (listed !== undefined) return listed; if (of !== d) return true; const name = (f as ts.FunctionDeclaration).name ?? (ts.isVariableDeclaration(at) ? at.name : undefined);
    if (ts.isCallExpression(at) && at.arguments.includes(f as ts.Expression)) { const by = checker.getResolvedSignature(at)?.declaration; return (!!by && (!outside(by) || program.isSourceFileDefaultLibrary(by.getSourceFile()))) || away; } // what a package gives
    const by = name && ts.isIdentifier(name) && (ts.isFunctionDeclaration(f) || (ts.isVariableDeclaration(at) && !!(ts.getCombinedNodeFlags(at) & ts.NodeFlags.Const))) ? symbolOf(name) : undefined; if (!by) return true; if (of.initializer && ask(of.initializer)) return true;
    return (calls.get(by) ?? []).some((n) => { if (n === name || ts.isImportSpecifier(n.parent) || ts.isExportSpecifier(n.parent)) return false; let c: ts.Node = n; if (ts.isPropertyAccessExpression(c.parent) && c.parent.name === c) c = c.parent; if (ts.isCallExpression(c.parent) && c.parent.arguments.includes(c as ts.Expression)) return fromList(c.parent) ?? true; if (!ts.isCallExpression(c.parent) || c.parent.expression !== c || c.parent.arguments.slice(0, i + 1).some(ts.isSpreadElement)) return true; const a = c.parent.arguments[i]; return !!a && ask(a); });
  };
  const handsOver = (e: ts.Node): boolean => { const x = plain(e); fresh(); return containing(typeAt(x)) || ((loose(typeAt(x)) || isList(x)) && mayHold(x)); }; // is one of them in what is given away here?
  const calledElse = (e: ts.Node, t: ts.Type): void => { const to = t.flags & F.TypeParameter ? t : checker.getNonNullableType(based(t)); if (lies.some((l) => l === to || (checker.isTypeAssignableTo(l, to) && checker.isTypeAssignableTo(to, l))) || vague(to) || !(to.flags & (F.Object | F.Union | F.Intersection)) || containing(to, false, false)) return; fresh(); if (mayBeOne(e)) lies.push(to); };
  for (let before = ''; before !== `${away} ${lies.length}`;) { // each of them can show more of the others
    before = `${away} ${lies.length}`; for (const of of every) walk(of, (n) => {
      if (ts.isAsExpression(n) || ts.isTypeAssertionExpression(n)) calledElse(n.expression, typeAt(n)); else if (ts.isExpression(n) && !ts.isPartOfTypeNode(n) && typeAt(n).flags & F.Any) { const to = checker.getContextualType(n); if (to) calledElse(n, to); }
      if (ts.isCallExpression(n)) { const by = checker.getResolvedSignature(n), is = by && checker.getTypePredicateOfSignature(by); if (is?.type && is.parameterIndex !== undefined && is.parameterIndex >= 0 && n.arguments[is.parameterIndex]) calledElse(n.arguments[is.parameterIndex], is.type); }
      if (away) return; if (ts.isThrowStatement(n) && handsOver(n.expression)) away = true;
      if ((ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) && isSet(n) && (loose(typeAt(n.expression)) || loose(typeAt(n)) || (ts.isPropertyAccessExpression(n) && outside(symbolOf(n.name)?.declarations?.[0])))) { const p = n.parent; if (!(ts.isBinaryExpression(p) && p.left === n) || handsOver(p.right)) { if (ts.isBinaryExpression(p) ? true : !ts.isPrefixUnaryExpression(p) && !ts.isPostfixUnaryExpression(p) && !ts.isDeleteExpression(p)) away = true; } } // `x.it = shop`
      if (!(ts.isCallExpression(n) || ts.isNewExpression(n)) || /^console\.\w+$|\.(bind|call)$/.test(n.expression.getText()) || library(n, /^JSON$/)) return; const by = checker.getResolvedSignature(n), d = by?.declaration;
      if (by && d && !outside(d) && (ts.isConstructorDeclaration(d) || ts.isConstructSignatureDeclaration(d) || (d as ts.FunctionLikeDeclaration).body || isOne(checker.getReturnTypeOfSignature(by)))) return; const on = ts.isPropertyAccessExpression(n.expression) ? typeAt(n.expression.expression) : undefined;
      if (!(on && containing(on, false, false)) && (n.arguments ?? []).some((a) => handsOver(ts.isSpreadElement(a) ? a.expression : a))) away = true; // but for a list or a map that says so itself: `shops.set('a', shop)`
    });
  }
  const TAKES = /^(values|entries|assign|create|getOwnPropertyDescriptors?|defineProperty|defineProperties|setPrototypeOf|getPrototypeOf|groupBy|apply|construct|get|set|deleteProperty)$/, byNoName = (n: ts.Node): never => stop(`this can take an object of ${name} apart, or change what is in it, without saying a name. Give what is used here a type that says what it is`, n), apart = (e: ts.Node, n: ts.Node): void => { fresh(); if (mayBeOne(e)) byNoName(n); };
  for (const at of every) walk(at, (n) => {
    const p = n.parent, t = nameOf(n);
    if (t !== undefined) {
      const on = ts.isPropertyAccessExpression(p) && p.name === n ? p : ts.isElementAccessExpression(p) && p.argumentExpression === n ? p : undefined, part = ts.isBindingElement(p) && ts.isObjectBindingPattern(p.parent) && (p.propertyName ?? p.name) === n ? p.parent : (ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) && p.name === n && isSet(p.parent) ? p.parent : undefined;
      if ((on && (on.expression.kind !== ts.SyntaxKind.ThisKeyword || others.includes(at))) || part) { // `this.pay` is known already
        const of = typeAt(on?.expression ?? part!), near = (): boolean => { if (couldBe(of)) return true; fresh(); return !!on && isLie(of) && mayBeOne(on.expression); };
        if (isOurs(on && symbolOf(n)) || isOurs(checker.getPropertyOfType(checker.getNonNullableType(of), t)) || (hidden.has(t) && (loose(of) || part?.kind === ts.SyntaxKind.ObjectLiteralExpression)) || (!!on && stores.has(t) && loose(of) && (fresh(), mayBeOne(on.expression)))) stop(`\`${t}\` belongs to ${name}, and what is done with it here isn't in the claim`, n);
        if (/^(constructor|__proto__)$/.test(t) && couldBe(of)) apart(on?.expression ?? part!, n); if (used.has(t) && on && isSet(on) && near()) stop(`\`${t}\` gets another value here, and ${entry} uses it`, n);
        if (t === method && !fixed(t) && (part || !isCalled(on!)) && near()) taken(n, t);
      }
      if (t === '__proto__' && ts.isPropertyAssignment(p) && p.name === n) apart(p.initializer, n);
    }
    if (ts.isElementAccessExpression(n) && !ts.isStringLiteralLike(n.argumentExpression) && !(based(checker.getTypeAtLocation(n.argumentExpression)).flags & F.NumberLike)) apart(n.expression, n);
    if (ts.isSpreadAssignment(n) || ts.isJsxSpreadAttribute(n)) { if (isSet(n.parent)) { let to: ts.Node = n.parent; while (ts.isParenthesizedExpression(to.parent)) to = to.parent; if (ts.isBinaryExpression(to.parent)) apart(to.parent.right, n); else stop(`this can take an object of ${name} apart`, n); } else apart(n.expression, n); } if (ts.isForInStatement(n)) apart(n.expression, n);
    // `const { [key]: part, ...rest } = x`
    if (ts.isBindingElement(n) && ts.isObjectBindingPattern(p) && (n.dotDotDotToken || (n.propertyName && ts.isComputedPropertyName(n.propertyName)))) { const of = p.parent, t = typeAt(p); if (isOne(t) || ((vague(t) || isLie(t)) && !(ts.isVariableDeclaration(of) && of.initializer))) stop(`this can take an object of ${name} apart, without saying a name`, n); if (ts.isVariableDeclaration(of) && of.initializer) apart(of.initializer, n); }
    if (ts.isComputedPropertyName(n) && ts.isPropertyAssignment(p) && isSet(p.parent)) { let to: ts.Node = p.parent; while (ts.isParenthesizedExpression(to.parent)) to = to.parent; if (ts.isBinaryExpression(to.parent)) apart(to.parent.right, n); else byNoName(n); }
    const by = library(n, /^(ObjectConstructor|Reflect)$/), l = (n as ts.CallExpression).arguments; if (by && TAKES.test(by)) for (const a of by === 'assign' ? l : l.slice(0, 1)) apart(ts.isSpreadElement(a) ? a.expression : a, n);
    if (library(n, /^JSON$/) === 'stringify' && l[1] && typeAt(l[1]).getCallSignatures().length && handsOver(l[0])) byNoName(n); if (library(n, /^ProxyConstructor$/) && l?.[0]) apart(l[0], n);
    if (ts.isIdentifier(n) && /^(Object|Reflect)$/.test(n.text) && !ts.isPartOfTypeNode(n) && outside(symbolOf(n)?.declarations?.[0]) && !(ts.isPropertyAccessExpression(p) && (p.expression === n ? ts.isCallExpression(p.parent) && p.parent.expression === p : true)) && !ts.isBinaryExpression(p) && nameOf((p as { name?: ts.Node }).name) !== n.text) stop(`the tool can't see what is done with \`${n.text}\` here, and it can take an object of ${name} apart`, n);
    // `(shop as unknown as { pay(o: string): void }).pay`
    if (!hidden.size || !ts.isExpression(n) || ts.isPartOfTypeNode(n) || n.kind === ts.SyntaxKind.ThisKeyword) return; const from = checker.getTypeAtLocation(n), said = ts.isAsExpression(p) || ts.isTypeAssertionExpression(p) ? checker.getTypeAtLocation(p) : checker.getContextualType(n);
    if (said && couldBe(from) && !loose(said) && shows(said) && !shows(from)) stop(`an object of ${name} is called something else here, and then the tool can't see what is done with it`, n);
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
