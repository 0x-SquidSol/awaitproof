// What could run at a call that only says `hook(order)`, `bus.emit(order)` or `this.log.info(order)`? `tool/overlapping.ts` follows each name to what it stands for. Where
// that isn't enough, this lists all functions of the program that could be the one: whatever was put somewhere, if it fits. It is meant to list too many, never too few.
//
//   x.f(…)        every `f` of an object, a class or an assignment that could be `x`
//   f(…)          if `f` is a parameter or a variable that gets its value later: every function that is kept somewhere, if it can be called like this
//   bus.emit(…)   if `bus` comes from a package: every function that the same package was given
import ts from 'typescript';
import { hidden, isVague } from './hidden.ts';

/** `e`: the function. `from`: the packages that have it. `unnamed`: it was put into an object under a name that isn't known, as in `hooks[key] = f`. */
type Kept = { e: ts.Node; from: string[]; unnamed?: boolean };
type Member = { e: ts.Node; of: ts.Type; loose: boolean };
type Ask = {
  checker: ts.TypeChecker; program: ts.Program; project: ts.SourceFile[]; symbolOf: (n: ts.Node) => ts.Symbol | undefined; strip: (n: ts.Node) => ts.Node; up: (n: ts.Node) => ts.Node;
  isType: (n: ts.Node) => boolean; hasBody: (n: ts.Node) => boolean; fileOf: (t: ts.Type) => ts.Symbol | undefined; loadAt: (n: ts.Node) => { files: ts.Symbol[]; parts?: string[] } | undefined; // `import(p)`: each file that it can be, and what is taken out of it, if that is known
  entry: ts.Node[]; // the function itself, and the one around it: what is given to those is always kept
};
/** `couldRun`: for a name, or for what is called without one. `takenOut`: for what comes out of something without a name, as in `const h = hooks[0]`. `unseen`: what runs without a call in the code. `isClear`: each call that gives this parameter its value is seen, and what it gives is only called. */
export type Hooks = { couldRun: (n: ts.Node) => ts.Node[]; takenOut: (n: ts.Node) => ts.Node[]; unseen: ts.Node[]; isClear: (p: ts.ParameterDeclaration) => boolean; canBe: (of: ts.Type, t: ts.Type, name: string) => boolean };

const F = ts.TypeFlags, ANY = F.Any | F.Unknown, walk = (n: ts.Node, f: (n: ts.Node) => void): void => { f(n); ts.forEachChild(n, (c) => walk(c, f)); };
// Functions of JavaScript itself that call what they are given, and don't keep it. All others keep it, such as `list.push(f)`.
const CALLS = /^(map|forEach|filter|find|findIndex|findLast|findLastIndex|some|every|reduce|reduceRight|flatMap|sort|toSorted|from|then|catch|finally|replace|replaceAll|setTimeout|setInterval|setImmediate|queueMicrotask|nextTick|requestAnimationFrame|parse|stringify|Promise)$/;
// What JavaScript calls by itself, without a call in the code
const BY_ITSELF = /^(toString|valueOf|toJSON|then)$/, LISTENS = /^(addEventListener|on[a-z]+)$/, TELLS = /^(dispatchEvent|abort|click|submit|requestSubmit|reset|focus|blur|postMessage)$/;
// What gives an object parts that run when they are read or set
const DEFINES = /^(create|defineProperty|defineProperties|setPrototypeOf)$/;

/** `{ refund }` or `{ refund: again }`, and not `{ ...all }` or `{ [name]: again }`. */
export const isNamed = (e: ts.BindingElement): boolean => { const k = e.propertyName ?? e.name; return !e.dotDotDotToken && (ts.isIdentifier(k) || ts.isStringLiteralLike(k)); };

export function hooks({ checker, program, project, symbolOf, strip, up, isType, hasBody, fileOf, loadAt, entry }: Ask): Hooks {
  const mine = new Set(project), typeAt = new Map<ts.Node, ts.Type>(), typeOf = (n: ts.Node): ts.Type => { let t = typeAt.get(n); if (!t) { const all = checker.getTypeAtLocation(n); typeAt.set(n, t = all.flags & F.Unknown ? all : checker.getNonNullableType(all)); } return t; }, isOutside = (d: ts.Node | undefined) => !!d && !mine.has(d.getSourceFile());
  const signatures = (t: ts.Type, made = false): readonly ts.Signature[] => (t.isUnionOrIntersection() ? t.types.flatMap((x) => signatures(x, made)) : checker.getSignaturesOfType(checker.getBaseConstraintOfType(t) ?? t, made ? ts.SignatureKind.Construct : ts.SignatureKind.Call)), isFunction = (t: ts.Type): boolean => signatures(t).length > 0 || signatures(t, true).length > 0 || (t.symbol?.name === 'Function' && isOutside(t.symbol.declarations?.[0]));
  // The package that something comes from. Of Node, the file, such as `node:events`. Of JavaScript and the browser, only what listens or tells.
  const packageOf = (d: ts.Node | undefined, name = ''): string[] => {
    if (!d || !isOutside(d)) return []; const at = d.getSourceFile(), node = /\/node_modules\/(?:@types\/node|bun-types|@types\/bun)\/(.*)\.d\.[cm]?ts$/.exec(at.fileName); if (node) return [`node:${node[1]}`, ...(LISTENS.test(name) || TELLS.test(name) ? ['events'] : [])];
    if (program.isSourceFileDefaultLibrary(at)) return LISTENS.test(name) || TELLS.test(name) ? ['events'] : []; return [/.*\/node_modules\/((?:@[^/]+\/)?[^/]+)\//.exec(at.fileName)?.[1].replace(/^@types\//, '') ?? at.fileName];
  };
  const fromPackage = (t: ts.Type): string[] => (t.isUnionOrIntersection() ? t.types.flatMap(fromPackage) : (t.symbol ?? t.aliasSymbol)?.declarations?.some((d) => !program.isSourceFileDefaultLibrary(d.getSourceFile())) ? [...new Set((t.symbol ?? t.aliasSymbol)!.declarations!.flatMap((d) => packageOf(d)))] : []);
  // The same for a single type, such as `in:…` for everything that `interface Bus` has, if its code isn't seen. Also in the project: `declare module 'bus' { … }`, or an interface.
  const typeIn = (d: ts.Node | undefined): string[] => {
    if (!d || (!isOutside(d) && (hasBody(d) || ts.isVariableDeclaration(d) || ts.isParameter(d) || ts.isPropertyAssignment(d) || ts.isShorthandPropertyAssignment(d) || ts.isPropertyDeclaration(d)) && !isDeclared(d)) || program.isSourceFileDefaultLibrary(d.getSourceFile())) return [];
    let x = d; while (!ts.isSourceFile(x) && !ts.isInterfaceDeclaration(x) && !ts.isTypeLiteralNode(x) && !ts.isClassLike(x) && !ts.isModuleBlock(x)) x = x.parent; return [`in:${x.getSourceFile().fileName}:${x.pos}`];
  }, isDeclared = (d: ts.Node): boolean => { for (let x = d; !ts.isSourceFile(x); x = x.parent) if (ts.canHaveModifiers(x) && ts.getModifiers(x)?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)) return true; return d.getSourceFile().isDeclarationFile; };
  const typesOf = new Map<ts.Type, string[]>(), typesIn = (t: ts.Type): string[] => { let l = typesOf.get(t); if (!l) typesOf.set(t, l = [...new Set(namedIn(t))]); return l; };
  const namedIn = (t: ts.Type): string[] => (t.isUnionOrIntersection() ? t.types.flatMap(typesIn) : [...(t.symbol?.declarations ?? []).filter((d) => ts.isInterfaceDeclaration(d) || ts.isTypeLiteralNode(d) || (ts.isClassLike(d) && (isOutside(d) || isDeclared(d)))).flatMap(typeIn), ...(t.symbol?.declarations?.some((d) => ts.isClassLike(d) && !isOutside(d)) ? basesOf(t).flatMap(typesIn) : [])]);
  const basesOf = (t: ts.Type): ts.Type[] => { const at = (t as ts.TypeReference).target ?? t; return at.isClassOrInterface() ? checker.getBaseTypes(at) : []; };
  // `class Mine extends Logger { write() { … } }`: if the package calls its own `write`, it is this one that runs. So for a name in a class of the project, the packages that it has it from.
  const unseenIn = (t: ts.Type): ts.Node[] => (t.isUnionOrIntersection() ? t.types.flatMap(unseenIn) : [...(t.symbol?.declarations ?? []).filter((d) => ts.isClassLike(d) && (isOutside(d) || isDeclared(d))), ...basesOf(t).flatMap(unseenIn)]);
  const replaces = (c: ts.Node, name: string | undefined): string[] => {
    const by = ts.isClassLike(c) ? c.heritageClauses?.find((h) => h.token === ts.SyntaxKind.ExtendsKeyword)?.types[0] : undefined; if (!by) return []; const of = basesOf(checker.getDeclaredTypeOfSymbol((c as unknown as { symbol: ts.Symbol }).symbol)); if (!of.length || of.some(isLoose)) return rootOf(by.expression);
    return name === undefined || of.some((t) => checker.getPropertyOfType(t, name)) ? of.flatMap(unseenIn).flatMap((d) => [...packageOf(d, name), ...typeIn(d)]) : [];
  };

  // `interface Events { emit(o: string): void }` of the project can stand for `bus` of a package: `new Shop(bank, bus)`. So for each such type, what was given where it is asked for.
  const standsFor = new Map<string, Set<ts.Type>>(); for (const f of project) walk(f, (n) => {
    if (!ts.isExpression(n) || isType(n) || !(ts.isIdentifier(n) || ts.isPropertyAccessExpression(n) || ts.isCallExpression(n) || ts.isNewExpression(n) || ts.isAsExpression(n))) return; const want = checker.getContextualType(n); if (!want) return; const ids = typesIn(checker.getNonNullableType(want)); if (!ids.length) return;
    const t = ts.isAsExpression(n) ? typeOf(strip(n)) : typeOf(n); if (typesIn(t).some((x) => !ids.includes(x))) for (const x of ids) { const l = standsFor.get(x); if (l) l.add(t); else standsFor.set(x, new Set([t])); }
  });
  const namesIn = new Map<ts.Type, Map<string, string[]>>(), memberIn = (t: ts.Type, name: string): string[] => { let l = namesIn.get(t); if (!l) namesIn.set(t, l = new Map()); let x = l.get(name); if (!x) l.set(name, x = [...new Set(memberOf(t, name, new Set()))]); return x; };
  const memberOf = (t: ts.Type, name: string, been: Set<string>): string[] => typesIn(t).flatMap((x) => { if (been.has(x)) return []; been.add(x); return [x, ...[...(standsFor.get(x) ?? [])].flatMap((y) => [...(checker.getPropertyOfType(y, name)?.declarations ?? []).flatMap(typeIn), ...memberOf(y, name, been)])]; });
  // All packages whose objects are in there: `fromBus(bus).subscribe(f)`
  const through = (n: ts.Node, depth = 0): string[] => {
    const out: string[] = []; for (let x = strip(n); ; x = strip(x.expression)) {
      if (ts.isCallExpression(x) || ts.isNewExpression(x)) for (const a of x.arguments ?? []) { const t = typeOf(a); if (!isFunction(t)) out.push(...fromPackage(t), ...typesIn(t), ...(isLoose(t) ? rootOf(a) : [])); }
      if (ts.isPropertyAccessExpression(x) || ts.isElementAccessExpression(x) || ts.isCallExpression(x) || ts.isNewExpression(x) || ts.isAwaitExpression(x)) continue; const d = ts.isIdentifier(x) ? symbolOf(x)?.declarations?.[0] : undefined; return d && depth < 9 && ts.isVariableDeclaration(d) && d.initializer ? [...out, ...through(d.initializer, depth + 1)] : out;
    }
  };

  // Without types, by what it was imported from: `bus` in `const bus = createBus()`. `?` if that can't be seen, and then it can be any package.
  const rootOf = (n: ts.Node, depth = 0): string[] => {
    let x = strip(n); while (ts.isPropertyAccessExpression(x) || ts.isElementAccessExpression(x) || ts.isCallExpression(x) || ts.isNewExpression(x) || ts.isAwaitExpression(x)) x = strip(x.expression); const s = ts.isIdentifier(x) ? checker.getSymbolAtLocation(x) : undefined; let d: ts.Node | undefined = s?.declarations?.[0]; if (!d || depth > 9) return ['?'];
    while (ts.isBindingElement(d) || ts.isBindingName(d) || ts.isImportSpecifier(d) || ts.isNamedImports(d) || ts.isNamespaceImport(d) || ts.isImportClause(d)) d = d.parent; if (ts.isImportDeclaration(d)) { const from = (d.moduleSpecifier as ts.StringLiteral).text; if (!/^\./.test(from)) return [from.startsWith('node:') ? from : /^(@[^/]+\/)?[^/]+/.exec(from)![0]]; const real = symbolOf(x), at = real?.declarations?.[0]; return at && ts.isVariableDeclaration(at) && at.initializer ? rootOf(at.initializer, depth + 1) : ['?']; }
    return ts.isVariableDeclaration(d) && d.initializer ? rootOf(d.initializer, depth + 1) : ['?'];
  }, isLoose = (t: ts.Type) => !!(t.flags & ANY);

  // ---- does a function of the project only call what it is given, right away? ----
  const asked = new Map<ts.Node, boolean>(), refs = new Map<ts.Symbol, ts.Node[]>(); for (const f of project) walk(f, (n) => { const s = ts.isIdentifier(n) && !isType(n) ? symbolOf(n) : undefined; if (s) refs.set(s, [...(refs.get(s) ?? []), n]); });
  const around = (n: ts.Node): ts.Node => { let x = n.parent; while (!ts.isSourceFile(x) && !ts.isFunctionLike(x)) x = x.parent; return x; };
  const justCalls = (c: ts.CallExpression | ts.NewExpression, i: number): boolean => {
    const d = checker.getResolvedSignature(c)?.declaration, e = strip(c.expression), name = ts.isPropertyAccessExpression(e) ? e.name.text : e.getText(); if (!d || ts.isJSDocSignature(d)) return false;
    if (ts.isFunctionDeclaration(d) && !d.body && ts.getCombinedModifierFlags(d) & ts.ModifierFlags.Ambient && /^set(Timeout|Interval|Immediate)$/.test(name)) return true;
    if (isOutside(d)) return CALLS.test(name) && (program.isSourceFileDefaultLibrary(d.getSourceFile()) || /^(set(Timeout|Interval|Immediate)|queueMicrotask|nextTick)$/.test(name)); const p = d.parameters[i]; return !!p && hasBody(d) && onlyCalled(p);
  };
  const onlyCalled = (p: ts.ParameterDeclaration): boolean => {
    const had = asked.get(p); if (had !== undefined) return had; asked.set(p, false); const f = p.parent, s = ts.isIdentifier(p.name) ? symbolOf(p.name) : undefined; if (!s || p.dotDotDotToken || p.initializer || entry.includes(f) || ts.isParameterPropertyDeclaration(p, f)) return false; let uses = false; if ((f as ts.FunctionLikeDeclaration).body) walk((f as ts.FunctionLikeDeclaration).body!, (n) => { if (ts.isIdentifier(n) && n.text === 'arguments') uses = true; }); if (uses) return false;
    const inPlace = (n: ts.Node): boolean => { const g = around(n); if (g === f) return true; if (!ts.isArrowFunction(g) && !ts.isFunctionExpression(g)) return false; const at = up(g), q = at.parent; return (ts.isCallExpression(q) || ts.isNewExpression(q)) && (q.expression === at || justCalls(q, q.arguments?.indexOf(at as ts.Expression) ?? -1)) && inPlace(g); };
    const yes = (refs.get(s) ?? []).every((n) => { if (n === p.name) return true; if (!inPlace(n)) return false; const at = up(n), q = at.parent; return (ts.isCallExpression(q) && q.expression === at) || ((ts.isCallExpression(q) || ts.isNewExpression(q)) && !!q.arguments?.includes(at as ts.Expression) && justCalls(q, q.arguments.indexOf(at as ts.Expression))) || ((ts.isIfStatement(q) || ts.isPrefixUnaryExpression(q)) && true); }); asked.set(p, yes); return yes;
  };
  // Has it a name, and is it only called by that? Then what it gives back is found where it is called.
  const isOnlyCalled = (f: ts.Node): boolean => {
    if (ts.isSourceFile(f)) return true; const at = up(f), q = at.parent, name = ts.isFunctionDeclaration(f) ? f.name : ts.isVariableDeclaration(q) && ts.getCombinedNodeFlags(q) & ts.NodeFlags.Const ? q.name : undefined, s = name && ts.isIdentifier(name) ? symbolOf(name) : undefined; if (ts.isCallExpression(q) && q.expression === at) return true;
    return !!s && (refs.get(s) ?? []).every((n) => n === name || ts.isImportSpecifier(n.parent) || ts.isExportSpecifier(n.parent) || (ts.isCallExpression(up(n).parent) && (up(n).parent as ts.CallExpression).expression === up(n)));
  };
  const isClear = (p: ts.ParameterDeclaration): boolean => { // not in `hooks.forEach((h) => h(order))`: there, `h` is whatever is in the list
    const f = p.parent, at = up(f), q = at.parent, name = (f as ts.FunctionLikeDeclaration).name ?? (ts.isVariableDeclaration(q) && ts.getCombinedNodeFlags(q) & ts.NodeFlags.Const ? q.name : undefined), s = name && ts.isIdentifier(name) ? symbolOf(name) : undefined; if (!onlyCalled(p)) return false; if (ts.isCallExpression(q) && q.expression === at) return true;
    return !!s && (ts.isFunctionDeclaration(f) || ts.isVariableDeclaration(q)) && (refs.get(s) ?? []).every((n) => n === name || ts.isImportSpecifier(n.parent) || ts.isExportSpecifier(n.parent) || (ts.isCallExpression(up(n).parent) && (up(n).parent as ts.CallExpression).expression === up(n)));
  };

  // ---- every function that is kept somewhere ----
  const kept: Kept[] = [], members = new Map<string, Member[]>(), unseen: ts.Node[] = [], changed = new Map<string, ts.Node[]>();
  let anyName = false; // is there something like `Object.fromEntries(hooks)`? Then a function can have any name
  let gives = false; // is there something like `get<X>(name): X`, that gives back what is `any` or `unknown`?
  const isX = (t: ts.Type): boolean => !!(t.flags & F.TypeParameter) || (t.isUnionOrIntersection() && t.types.some(isX)), asX = (e: ts.Node, t: ts.Type): boolean => isX(t) && !!(checker.getTypeAtLocation(e).flags & ANY);
  const member = (name: string | undefined, e: ts.Node, of: ts.Node): void => { if (name !== undefined && BY_ITSELF.test(name)) unseen.push(e); if (name === undefined) { kept.push({ e, from: [], unnamed: true }); return; } members.set(name, [...(members.get(name) ?? []), { e, of: ts.isClassExpression(of) ? checker.getDeclaredTypeOfSymbol((of as unknown as { symbol: ts.Symbol }).symbol) : typeOf(of), loose: !ts.isClassLike(of) && !typeOf(of).isClass() }]); };
  const nameOf = (n: ts.Node | undefined): string | undefined => (n && (ts.isIdentifier(n) || ts.isPrivateIdentifier(n) || ts.isStringLiteralLike(n) || ts.isNumericLiteral(n)) ? n.text : n && ts.isComputedPropertyName(n) ? nameOf(n.expression) : undefined);
  const keep = (e: ts.Node, at: ts.Node): void => {
    const q = at.parent, top = up(q), again = () => keep(e, top), all = (from: string[] = []) => void kept.push({ e, from });
    if ((ts.isConditionalExpression(q) && q.condition !== at) || (ts.isBinaryExpression(q) && (q.operatorToken.kind === ts.SyntaxKind.BarBarToken || q.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken || q.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || (q.operatorToken.kind === ts.SyntaxKind.CommaToken && q.right === at)))) return again();
    if (ts.isBinaryExpression(q)) {
      if (q.operatorToken.kind < ts.SyntaxKind.FirstAssignment || q.operatorToken.kind > ts.SyntaxKind.LastAssignment || q.left === at) return; const to = strip(q.left); if (!ts.isPropertyAccessExpression(to) && !ts.isElementAccessExpression(to)) return all();
      const name = ts.isPropertyAccessExpression(to) ? to.name.text : nameOf(to.argumentExpression), d = ts.isPropertyAccessExpression(to) ? symbolOf(to.name)?.declarations?.[0] : undefined, own = d && !isOutside(d) ? replaces(d.parent, name) : []; if (own.length) all(own); if (name && isOutside(d)) { changed.set(name, [...(changed.get(name) ?? []), e]); all([...packageOf(d, name), ...fromPackage(typeOf(to.expression))]); } return member(name, e, to.expression);
    }
    if (ts.isPropertyAssignment(q)) { if (q.initializer === at) member(nameOf(q.name), e, q.parent); return; } if (ts.isShorthandPropertyAssignment(q)) return member(q.name.text, e, q.parent); if (ts.isPropertyDeclaration(q)) { if (q.initializer === at) member(nameOf(q.name), e, q.parent); return; }
    if (ts.isJsxExpression(q)) return member(ts.isJsxAttribute(q.parent) ? q.parent.name.getText() : undefined, e, q.parent);
    if (ts.isCallExpression(q) || ts.isNewExpression(q)) {
      if (q.expression === at) return; const i = q.arguments!.indexOf(at as ts.Expression), d = checker.getResolvedSignature(q)?.declaration, c = strip(q.expression), name = ts.isPropertyAccessExpression(c) ? c.name.text : c.getText(); if (justCalls(q, i)) return;
      if (isObjects(q)) kept.push({ e, from: [], unnamed: true }); // `Reflect.set(hooks, name, f)`
      if (!isOutside(d)) { const own = [...typeIn(d), ...(ts.isPropertyAccessExpression(c) ? typesIn(typeOf(c.expression)) : [])]; if (own.length) all(own); if (!isFunction(typeOf(e)) && !isLoose(typeOf(e))) return; const p = d && !ts.isJSDocSignature(d) ? d.parameters[i] : undefined; if (p && ts.isParameterPropertyDeclaration(p, p.parent)) { const from = replaces(p.parent.parent, nameOf(p.name)); if (from.length) all(from); member(nameOf(p.name), e, p.parent.parent); } if (!d && isLoose(typeOf(ts.isPropertyAccessExpression(c) ? c.expression : c))) all(rootOf(c)); return all(); }
      const from = [...packageOf(d, name), ...typeIn(d), ...(ts.isPropertyAccessExpression(c) ? [...fromPackage(typeOf(c.expression)), ...typesIn(typeOf(c.expression))] : [])], more = [...(ts.isPropertyAccessExpression(c) ? through(c.expression) : []), ...q.arguments!.filter((a) => a !== at && !isFunction(typeOf(a))).flatMap((a) => [...fromPackage(typeOf(a)), ...typesIn(typeOf(a)), ...through(a)])], others = q.arguments!.some((a) => a !== at && !ts.isObjectLiteralExpression(strip(a)) && typeOf(a).flags & (F.Object | F.NonPrimitive | ANY) && !isFunction(typeOf(a))); all([...from, ...more]); if (from.length ? others : more.length) all(); return; // `listen(list, f)` can also put it into the list
    }
    if (ts.isReturnStatement(q) || (ts.isArrowFunction(q) && q.body === at)) { const f = ts.isReturnStatement(q) ? around(q) : q; if (!entry.includes(f) && !isOnlyCalled(f)) { all(); all(['?']); } return; } // `add(() => hook)`: whoever calls that has the hook
    if (ts.isVariableDeclaration(q) || ts.isExpressionStatement(q) || ts.isVoidExpression(q) || ts.isTypeOfExpression(q) || ts.isPrefixUnaryExpression(q) || ts.isIfStatement(q) || (ts.isConditionalExpression(q) && q.condition === at) || ((ts.isPropertyAccessExpression(q) || ts.isElementAccessExpression(q)) && q.expression === at) || ts.isExportAssignment(q) || ts.isExpressionWithTypeArguments(q) || ts.isTaggedTemplateExpression(q)) return; // those are followed by their name
    all();
  };
  // A function of `Object`, `Reflect` or `Proxy` itself, however it is called: `const { defineProperty } = Object`
  const isObjects = (n: ts.Node): string | undefined => { if (!ts.isCallExpression(n) && !ts.isNewExpression(n)) return undefined; const d = checker.getResolvedSignature(n)?.declaration; if (!d || !program.isSourceFileDefaultLibrary(d.getSourceFile())) return undefined; const of = [d.parent, d.parent?.parent].map((x) => (x as { name?: ts.Node } | undefined)?.name?.getText() ?? '').find((x) => /^(ObjectConstructor|Reflect|ProxyConstructor)$/.test(x)); return of && (of === 'ProxyConstructor' ? 'Proxy' : (d as { name?: ts.Node }).name?.getText() ?? ''); };
  const isPackages = (d: ts.Node | undefined): boolean => isOutside(d) || (!!d && isDeclared(d)); // also if its types are written down here: `declare module 'bus' { … }`
  const isPlace = (n: ts.Node): boolean => { const p = n.parent as { name?: ts.Node; propertyName?: ts.Node; label?: ts.Node }; return (p.name === n && !ts.isShorthandPropertyAssignment(n.parent)) || p.propertyName === n || p.label === n || isType(n); };
  // `Object.values(all)`, after `import * as all`: that hands on each function of the file, and none of them is named. Only `all.name` is followed by its name. And what comes out of `import(p)` is `any`: for those there are `parts`, and nothing is left of their type.
  const isHandedOn = (n: ts.Node): boolean => {
    const at = up(n), q = at.parent; if (at !== n) return true; if (ts.isPropertyAccessExpression(q) || ts.isExpressionStatement(q) || ts.isExportAssignment(q)) return false; if (ts.isElementAccessExpression(q) && q.expression === at) return !ts.isStringLiteralLike(q.argumentExpression);
    return ts.isVariableDeclaration(q) ? (ts.isObjectBindingPattern(q.name) ? !q.name.elements.every(isNamed) : !fileOf(typeOf(q.name))) : !(ts.isBinaryExpression(q) && q.right === at && fileOf(typeOf(q.left)));
  };
  const loaded: ts.Type[] = [], handOn = (file: ts.Symbol, n: ts.Node, parts?: string[] | 'all', been: ts.Symbol[] = []): void => { if (!been.includes(file)) for (const x of checker.getExportsOfModule(file)) {
    if (Array.isArray(parts) && !parts.includes(x.name)) continue;
    const s = x.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(x) : x; if (s.flags & ts.SymbolFlags.ValueModule) { handOn(s, n, parts && 'all', [...been, file]); continue; } if (parts) loaded.push(checker.getTypeOfSymbol(s));
    for (const d of s.declarations ?? []) { const e = ts.isExportAssignment(d) ? d.expression : (d as { name?: ts.Node }).name ?? d; if (ts.isClassDeclaration(d)) typeAt.set(e, checker.getTypeOfSymbol(s)); if (s.flags & ts.SymbolFlags.Value && !isOutside(d) && isFunction(typeOf(e))) { kept.push({ e, from: [] }); if (parts) members.set(x.name, [...(members.get(x.name) ?? []), { e, of: typeOf(n), loose: true }]); else member(x.name, e, n); } }
  } };
  for (const file of project) walk(file, (n) => {
    const load = loadAt(n); if (load) for (const x of load.files) handOn(x, n, load.parts ?? 'all');
    if (ts.isClassLike(n)) for (const m of n.members) { const e = ts.isPropertyDeclaration(m) ? m.initializer : ts.isMethodDeclaration(m) || ts.isGetAccessor(m) || ts.isSetAccessor(m) ? m : undefined, from = e ? replaces(n, nameOf(m.name)) : []; if (e && from.length) kept.push({ e, from }); }
    if (ts.isMethodDeclaration(n) || ts.isGetAccessor(n) || ts.isSetAccessor(n)) member(nameOf(n.name), n, n.parent);
    if ((ts.isMethodDeclaration(n) || ts.isPropertyAssignment(n) || ts.isPropertyDeclaration(n)) && (BY_ITSELF.test(nameOf(n.name) ?? '') || (ts.isComputedPropertyName(n.name) && nameOf(n.name) === undefined))) unseen.push(n);
    if (ts.isAsExpression(n) || ts.isTypeAssertionExpression(n)) gives ||= asX(n.expression, checker.getTypeAtLocation(n)); else if (ts.isReturnStatement(n) || ts.isArrowFunction(n)) { const e = ts.isReturnStatement(n) ? n.expression : n.body, as = e && !ts.isBlock(e) && checker.getContextualType(e); gives ||= !!as && asX(e, as); }
    if (ts.isElementAccessExpression(n) && /^Symbol\./.test(n.argumentExpression.getText()) && ts.isBinaryExpression(up(n).parent) && (up(n).parent as ts.BinaryExpression).left === up(n)) unseen.push((up(n).parent as ts.BinaryExpression).right);
    if (ts.isGetAccessor(n) && n.body) walk(n.body, (c) => { // `{ ...x }`, `JSON.stringify(x)` and `const { f } = x` run it too. To make an object in there, or to give back what is there, runs nothing that matters
      const makes = ts.isNewExpression(c) || (ts.isCallExpression(c) && entry.slice(1).some((x) => symbolOf(strip(c.expression))?.declarations?.includes(x as ts.Declaration))); if (ts.isCallExpression(c) && !makes) unseen.push(c.expression); else if (ts.isNewExpression(c) || ts.isCallExpression(c)) unseen.push(...(c.arguments ?? []).filter((a) => ts.isCallExpression(strip(a)))); });
    // `[x.f] = …`, or `for (x.f of …)`
    const to = ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && (ts.isArrayLiteralExpression(n.left) || ts.isObjectLiteralExpression(n.left)) ? [n.left, n.right] : (ts.isForOfStatement(n) || ts.isForInStatement(n)) && !ts.isVariableDeclarationList(n.initializer) ? [n.initializer, n.expression] : undefined;
    if (to) walk(to[0], (x) => { if (ts.isPropertyAccessExpression(x)) member(x.name.text, to[1], x.expression); else if (ts.isElementAccessExpression(x)) member(nameOf(x.argumentExpression), to[1], x.expression); });
    const does = isObjects(n); if (does === 'Proxy') unseen.push(...((n as ts.NewExpression).arguments ?? [])); else if (does && DEFINES.test(does)) unseen.push(...(n as ts.CallExpression).arguments.slice(1)); if (does === 'set' || does === 'fromEntries') { const by = does === 'set' ? undefined : typeOf(n).getStringIndexType(); if (!by || isLoose(by) || isFunction(checker.getNonNullableType(by))) anyName = true; }
    if (ts.isCallExpression(n) && /(^|\.)assign$/.test(n.expression.getText()) && n.arguments[0] && !fromPackage(typeOf(n.arguments[0])).length && typeOf(n.arguments[0]).symbol?.declarations?.every(isOutside)) unseen.push(...n.arguments.slice(1)); // `Object.assign(console, { log: … })`
    if (!ts.isExpression(n) || isPlace(n) || ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n) || ts.isSatisfiesExpression(n) || ts.isTypeAssertionExpression(n) || ts.isConditionalExpression(n) || n.kind === ts.SyntaxKind.ThisKeyword || ts.isOmittedExpression(n) || ts.isSpreadElement(n)) return;
    const given = (ts.isCallExpression(n.parent) || ts.isNewExpression(n.parent)) && n.parent.expression !== n, t = ts.isIdentifier(n) && ts.isShorthandPropertyAssignment(n.parent) ? checker.getTypeOfSymbol(symbolOf(n) ?? checker.getSymbolAtLocation(n)!) : typeOf(n); if (isFunction(t) || isVague(t) || (ts.isAsExpression(n.parent) && isFunction(typeOf(n.parent))) || (given && !(t.flags & (F.StringLike | F.NumberLike | F.BooleanLike | F.BigIntLike | F.Null | F.Undefined | F.VoidLike)) && isPackages(checker.getResolvedSignature(n.parent as ts.CallExpression)?.declaration))) keep(n, up(n)); const all = fileOf(t); if (all && isHandedOn(n)) handOn(all, n);
  });

  // ---- what could it be? ----
  // Does a type say `X`, which stands for any type, as in `class Emitter<X>`? The program gives an `Emitter<string>`, and that isn't written in the class.
  const opened = new Map<ts.Type, boolean>(), isOpen = (t: ts.Type, depth = 0): boolean => {
    if (t.flags & F.Instantiable) return true; if (t.isUnionOrIntersection()) return t.types.some((x) => isOpen(x, depth)); if (!(t.flags & F.Object)) return false; const before = opened.get(t); if (before !== undefined) return before; if (depth > 4) return true; opened.set(t, false);
    const kind = (t as ts.ObjectType).objectFlags, each = kind & ts.ObjectFlags.Mapped && !t.aliasTypeArguments ? t.symbol?.declarations?.[0] : undefined; if (each) { let yes = false; walk(each, (n) => { const d = ts.isIdentifier(n) ? symbolOf(n)?.declarations?.[0] : undefined; if (d && ts.isTypeParameterDeclaration(d) && d.parent !== each) yes = true; }); opened.set(t, yes); return yes; } // `{ [P in K]: string }`
    const parts = (kind & ts.ObjectFlags.Reference ? checker.getTypeArguments(t as ts.TypeReference) : [...(t.aliasTypeArguments ?? []), ...(t.symbol && t.symbol.flags & ts.SymbolFlags.Class ? [] : [...[...signatures(t), ...signatures(t, true)].flatMap((g) => g.parameters), ...t.getProperties()].map((q) => checker.getTypeOfSymbol(q)))]), yes = parts.some((x) => isOpen(x, depth + 1)); opened.set(t, yes); return yes;
  };
  const bare = (t: ts.Type) => checker.getNonNullableType(checker.getBaseConstraintOfType(t) ?? t), hasAll = (a: ts.Type, b: ts.Type): boolean => { const names = new Set(checker.getPropertiesOfType(a).map((q) => q.escapedName)); return checker.getPropertiesOfType(b).every((q) => q.flags & ts.SymbolFlags.Optional || names.has(q.escapedName)); }; // all names of `b`
  const extendsIt = (t: ts.Type, of: ts.Type): boolean => { if (t.isUnionOrIntersection()) return t.types.some((x) => extendsIt(x, of)); const at = (t as ts.TypeReference).target ?? t; return !!t.symbol && (t.symbol === of.symbol || (at.isClassOrInterface() && checker.getBaseTypes(at).some((b) => extendsIt(b, of)))); };
  const fits = (a: ts.Type, b: ts.Type): boolean => { const [x, y] = [bare(a), bare(b)]; return !!((x.flags | y.flags) & ANY) || checker.isTypeAssignableTo(x, y) || checker.isTypeAssignableTo(y, x); };
  // `this.f = f` in a class with an `X` only passes on what was given there, and that is kept as well, with the type that it has
  const isPassed = (e: ts.Node): boolean => { const x = strip(e); let d: ts.Node | undefined = ts.isIdentifier(x) ? symbolOf(x)?.declarations?.[0] : ts.isPropertyAccessExpression(x) ? symbolOf(x.name)?.declarations?.[0] : undefined; while (d && (ts.isBindingElement(d) || ts.isBindingName(d))) d = d.parent; return !!d && (ts.isParameter(d) || ts.isPropertySignature(d) || (ts.isPropertyDeclaration(d) && !d.initializer)); };
  const fitting = (f: ts.Type, called: ts.Type, made: boolean, open: boolean): boolean => { // could `f` stand where `called` is called? What they give back doesn't matter
    const a = signatures(f, made), b = signatures(called, made); if (!a.length && signatures(f, !made).length) return false; if (!a.length || !b.length) return true; // `new x.Kind(…)` runs a class, and `x.f(…)` a function
    return a.some((x) => b.some((y) => { const need = x.parameters.filter((p) => { const d = p.valueDeclaration; return !(d && ts.isParameter(d) && (d.questionToken || d.initializer || d.dotDotDotToken)); }).length, rest = y.parameters.some((p) => p.valueDeclaration && ts.isParameter(p.valueDeclaration) && !!p.valueDeclaration.dotDotDotToken); if (rest || x.parameters.some((p) => p.valueDeclaration && ts.isParameter(p.valueDeclaration) && !!p.valueDeclaration.dotDotDotToken)) return true; return need <= y.parameters.length && x.parameters.every((p, i) => { const [v, w] = [p, y.parameters[i]].map((q) => q && checker.getTypeOfSymbol(q)); return !w || (open && isOpen(v)) || isOpen(w) || fits(v, w); }); }));
  };
  // Most functions of a program take the same few things. So what fits is asked once for each way to be called, and not for each function.
  const ids = new Map<ts.Type, number>(), id = (t: ts.Type): number => ids.get(t) ?? (ids.set(t, ids.size), ids.size - 1), shapes = new Map<ts.Type, string>(), answers = new Map<string, boolean>();
  const shapeOf = (t: ts.Type): string => { let k = shapes.get(t); if (k === undefined) shapes.set(t, k = [false, true].map((made) => signatures(t, made).map((g) => `(${g.parameters.map((p) => { const d = p.valueDeclaration; return `${id(checker.getTypeOfSymbol(p))}${d && ts.isParameter(d) ? (d.dotDotDotToken ? '*' : d.questionToken || d.initializer ? '?' : '') : '!'}`; }).join()})`).join('')).join('/')); return k; };
  const fitsCall = (f: ts.Type, called: ts.Type, made: boolean, open: boolean): boolean => { const k = `${shapeOf(f)}>${shapeOf(called)}>${made}${open}`; let yes = answers.get(k); if (yes === undefined) answers.set(k, yes = fitting(f, called, made, open)); return yes; };
  const once = <X,>(make: () => X): (() => X) => { let x: { made: X } | undefined; return () => (x ??= { made: make() }).made; }, free = once(() => hidden({ checker, project, isType, strip, signatures, fitsCall, shapeOf, loaded }));
  const isFree = (e: ts.Node): boolean => free().isFree(typeOf(e), !isPassed(e));
  const canCall = (e: ts.Node, called: ts.Type, made: boolean): boolean => fitsCall(typeOf(e), called, made, !isPassed(e)) || (signatures(typeOf(e), made).length > 0 && isFree(e));
  // `get<Mailer>('mailer')`, which gives back what it has as whatever is asked for: then an interface of the project can be anything with such a method
  const isAsked = (t: ts.Type): boolean => gives && (t.isUnionOrIntersection() ? t.types.some(isAsked) : !(t.symbol && t.symbol.flags & ts.SymbolFlags.Class) && !!t.symbol?.declarations?.some((d) => !isOutside(d)));
  const ones = new Map<ts.Type, Map<ts.Type, boolean>>(), isOne = (m: Member, of: ts.Type): boolean => { // by its type
    let l = ones.get(of); if (!l) ones.set(of, l = new Map()); let yes = l.get(m.of); if (yes === undefined) l.set(m.of, yes = fits(m.of, of) || ((isOpen(m.of) || isOpen(of)) && (hasAll(bare(m.of), bare(of)) || extendsIt(bare(of), m.of))) || isAsked(bare(of)) || free().isFreeObject(m.of)); return yes;
  };
  const grouped = (l: ts.Node[]): ts.Node[][] => { const all = new Map<string, ts.Node[]>(); for (const e of l) { const k = `${shapeOf(typeOf(e))}>${isPassed(e)}>${isFree(e)}`, g = all.get(k); if (g) g.push(e); else all.set(k, [e]); } return [...all.values()]; };
  const found = new Map<string, ts.Node[]>(), find = (k: string, make: () => ts.Node[]): ts.Node[] => { let l = found.get(k); if (!l) found.set(k, l = make()); return l; };
  const nameless = once(() => grouped(kept.filter((k) => k.unnamed || anyName).map((k) => k.e))), somewhere = once(() => grouped([...kept.filter((k) => !k.from.length).map((k) => k.e), ...[...members.values()].flatMap((l) => l.filter((m) => ts.isExpression(m.e)).map((m) => m.e))]));
  const fittingOf = (l: ts.Node[][], t: ts.Type, made: boolean): ts.Node[] => l.flatMap((g) => (canCall(g[0], t, made) ? g : []));
  const byName = (name: string, of: ts.Type, t: ts.Type, made = false): ts.Node[] => find(`${id(of)}>${shapeOf(t)}>${made}>${name}`, () => [...(members.get(name) ?? []).filter((m) => (m.loose || isOne(m, of)) && (canCall(m.e, t, made) || fits(m.of, of))).map((m) => m.e), ...fittingOf(nameless(), t, made)]);
  const anyOf = (t: ts.Type, made = false): ts.Node[] => find(`${shapeOf(t)}>${made}`, () => fittingOf(somewhere(), t, made)); // all that are kept somewhere, and fit: for a call that has no name to go by
  // All that were given to one of these packages
  const packs = once(() => { const all = new Map<string, ts.Node[]>(); for (const k of kept) for (const x of new Set(k.from)) { const l = all.get(x); if (l) l.push(k.e); else all.set(x, [k.e]); } return all; }), givenBy = (x: string): ts.Node[] => packs().get(x) ?? [];
  const givenTo = (from: string[]): ts.Node[] => (!from.length ? [] : from.includes('?') ? kept.filter((k) => k.from.length).map((k) => k.e) : [...new Set([...from, '?'])].flatMap(givenBy)); // `?`: it can be any of them
  const isGiven = (n: ts.Node): boolean => { // `res`, and `res.status(200).json`: where the function is called, that name stands too
    let x = strip(n); while (ts.isPropertyAccessExpression(x) || ts.isElementAccessExpression(x) || ts.isCallExpression(x) || ts.isAwaitExpression(x)) x = strip(x.expression); let d: ts.Node | undefined = ts.isIdentifier(x) ? symbolOf(x)?.declarations?.[0] : undefined; while (d && (ts.isBindingElement(d) || ts.isBindingName(d))) d = d.parent; return !!d && ts.isParameter(d) && d.parent !== entry[1];
  };
  const couldRun = (n: ts.Node): ts.Node[] => {
    if (ts.isExpression(n) && !ts.isIdentifier(n) && !ts.isPrivateIdentifier(n) && !ts.isStringLiteralLike(n)) return anyOf(typeOf(n), ts.isNewExpression(up(n).parent)); // `hooks[0](order)` or `find(order)(order)`
    const p = n.parent, on = (ts.isPropertyAccessExpression(p) && p.name === n) || (ts.isElementAccessExpression(p) && p.argumentExpression === n) ? p : undefined; if (!on && (!ts.isIdentifier(n) || isPlace(n))) return []; const whole = on ?? n, at = up(whole), made = ts.isNewExpression(at.parent) && at.parent.expression === at, called = made || (ts.isCallExpression(at.parent) && at.parent.expression === at), t = typeOf(whole), s = symbolOf(n), d = s?.declarations?.[0], text = (n as ts.Identifier).text, out: ts.Node[] = [];
    // a thing of a package, or a function of it. For what the function is given, such as `res`, only the same type counts: `app.post('/refund', (req, res) => refund(req, res))`
    const own = on ? [...typeIn(d), ...memberIn(typeOf(on.expression), text)] : called ? typeIn(d) : []; out.push(...own.flatMap(givenBy));
    if (!isGiven(whole) && !(ts.isIdentifier(n) && ts.isImportSpecifier(p))) { const from = [...(isOutside(d) ? packageOf(d, text) : []), ...fromPackage(t), ...(on && called && isLoose(typeOf(on.expression)) ? rootOf(on.expression) : [])]; out.push(...givenTo(from)); } if (on && isOutside(d)) out.push(...(changed.get(text) ?? []));
    if (on) { if (isFunction(t) || called || (t.flags & ANY)) out.push(...byName(text, typeOf(on.expression), t, made)); else out.push(...(members.get(text) ?? []).filter((m) => (ts.isGetAccessor(m.e) || ts.isSetAccessor(m.e)) && isOne(m, typeOf(on.expression))).map((m) => m.e)); return out; }
    if (!(isFunction(t) || called) || !d || isOutside(d) || isDeclared(d)) return d || !called ? out : [...out, ...anyOf(t, made)];
    if (ts.isBindingElement(d) && ts.isObjectBindingPattern(d.parent)) { const name = nameOf(d.propertyName ?? d.name); if (name !== undefined) out.push(...byName(name, typeOf(d.parent), t, made)); }
    // `const h: any = hooks[0]`, and then `h(order)`: `any` doesn't say that it is a function before it is called
    if (called && isLoose(t) && ts.isVariableDeclaration(d) && d.initializer && (ts.isCallExpression(strip(d.initializer)) || ts.isElementAccessExpression(strip(d.initializer)))) { const of = rootOf(d.initializer); return of.includes('?') ? [...out, ...anyOf(t, made)] : [...out, ...givenTo(of)]; }
    const plain = hasBody(d) || (ts.isVariableDeclaration(d) && !!d.initializer && !!(ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const)) || ts.isImportClause(d) || ts.isImportSpecifier(d) || ts.isNamespaceImport(d) || ts.isClassDeclaration(d) || ts.isEnumDeclaration(d); if (plain || (ts.isParameter(d) && isClear(d))) return out; return [...out, ...anyOf(t, made)];
  };
  // A function that comes out of a list, a map or a promise can be each one that is kept: `const h = hooks.get(name)`, and `h(order)` later.
  const takenOut = (n: ts.Node): ts.Node[] => {
    if (!(ts.isCallExpression(n) || ts.isAwaitExpression(n) || ts.isTaggedTemplateExpression(n) || (ts.isElementAccessExpression(n) && !ts.isStringLiteralLike(n.argumentExpression)))) return [];
    const said = typeOf(n), as = isVague(said) ? checker.getContextualType(n) : undefined, t = [said, ...(as ? [checker.getNonNullableType(as)] : [])].find(isFunction); if (!t) return []; // what is `any` counts as what it is used for: `run(hooks[0])`
    const c = ts.isAwaitExpression(n) ? strip(n.expression) : n, d = ts.isCallExpression(c) || ts.isTaggedTemplateExpression(c) ? checker.getResolvedSignature(c)?.declaration : undefined;
    if (d && !ts.isJSDocSignature(d)) {
      if (isOutside(d) && (!program.isSourceFileDefaultLibrary(d.getSourceFile()) || (d as { name?: ts.Node }).name?.getText() === 'bind')) return []; // a package has only what it was given, and `f.bind(x)` is `f`
      const own = isOutside(d) ? undefined : checker.getSignatureFromDeclaration(d), back = own && checker.getReturnTypeOfSignature(own); if (back && isFunction(checker.getNonNullableType(checker.getAwaitedType(back) ?? back))) return []; // what stands in there is read too. Not with `get<X>(name): X`, which doesn't say that it is a function
    }
    return [...(signatures(t).length || !signatures(t, true).length ? anyOf(t) : []), ...(signatures(t, true).length ? anyOf(t, true) : [])];
  };
  // Could the one that has `name` there be a `t`? By its type, or as one was given where that type is asked for: `const list: Refunds[] = [new Shop(…)]`
  const canBe = (of: ts.Type, t: ts.Type, name: string): boolean => { const ids = typesIn(t); return isLoose(of) || memberIn(of, name).some((x) => ids.includes(x)); };
  return { couldRun, takenOut, unseen, isClear, canBe };
}
