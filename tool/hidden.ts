// `hooks[0](order)` can't be a function that takes a number: its type says so. That holds as long as each function keeps its type. Here is where it doesn't:
//   hooks.push(f as any)                       a cast, or `any` and `unknown` on the way, for the function or for what it is in
//   // @ts-ignore                              TypeScript would say that it doesn't fit
//   const b: Both = { run(k: number) { … } }   where `Both` has `run(x: number | string): void`. TypeScript allows that for a method, and then it can be given a text
//   const all: (F | G)[] = list                and then `all.push(g)`: now there is a `G` in `list`, which says that it has only an `F`
// Such a function can turn up under any type. This lists too many of them, never too few.
import ts from 'typescript';

type Ask = {
  checker: ts.TypeChecker; project: ts.SourceFile[]; isType: (n: ts.Node) => boolean; strip: (n: ts.Node) => ts.Node; signatures: (t: ts.Type, made?: boolean) => readonly ts.Signature[];
  fitsCall: (f: ts.Type, called: ts.Type, made: boolean, open: boolean) => boolean; shapeOf: (f: ts.Type) => string; loaded: ts.Type[]; // what comes out of an `import(p)`, which is `any`
};
/** `isFree`: can a function of this type turn up under another one? `open`: also if its type says `X`, which stands for any type. `isFreeObject`: the same for an object, and what it has. */
export type Hidden = { isFree: (f: ts.Type, open: boolean) => boolean; isFreeObject: (t: ts.Type) => boolean };

const F = ts.TypeFlags, walk = (n: ts.Node, f: (n: ts.Node) => void): void => { f(n); ts.forEachChild(n, (c) => walk(c, f)); };
const ONLY_LOOKS = /^(Console|JSON|StringConstructor|NumberConstructor|BooleanConstructor)$/; // they take anything, and give none of it back
const GROWS = /^(push|unshift|splice|fill|set|add)$/, isLiteral = (n: ts.Node) => ts.isObjectLiteralExpression(n) || ts.isArrayLiteralExpression(n);

/** Does this type say nothing about what is in there? `any`, `unknown`, `object`, `{}`, `Function` and `Record<string, unknown>` */
export function isVague(t: ts.Type): boolean {
  if (t.flags & (F.Any | F.Unknown | F.NonPrimitive)) return true; if (!(t.flags & F.Object)) return false; if (/^(Function|Object)$/.test(t.symbol?.name ?? '') && t.symbol.declarations?.some((d) => /\/lib\.[^/]*\.d\.ts$/.test(d.getSourceFile().fileName))) return true;
  const each = t.getStringIndexType(); return each ? isVague(each) : !t.getProperties().length && !t.getCallSignatures().length && !t.getConstructSignatures().length && !t.getNumberIndexType();
}

export function hidden({ checker, project, isType, strip, signatures, fitsCall, shapeOf, loaded }: Ask): Hidden {
  const mine = new Set(project), bare = (t: ts.Type) => checker.getNonNullableType(t), at = (n: ts.Node) => bare(checker.getTypeAtLocation(n)), of = (s: ts.Symbol) => bare(checker.getTypeOfSymbol(s)), fits = (a: ts.Type, b: ts.Type) => checker.isTypeAssignableTo(a, b), isOutside = (t: ts.Type) => checker.isTupleType(t) || (!((t as ts.ObjectType).objectFlags & ts.ObjectFlags.Mapped) && !!t.symbol?.declarations?.length && t.symbol.declarations.every((d) => !mine.has(d.getSourceFile())));
  // `isOutside`: the type of a package, and not one that is made of others, such as `Partial<Box>`
  const argsOf = (t: ts.Type): readonly ts.Type[] => ((t as ts.ObjectType).objectFlags & ts.ObjectFlags.Reference ? checker.getTypeArguments(t as ts.TypeReference) : []), result = (g: ts.Signature) => bare(checker.getReturnTypeOfSignature(g));

  const isCalled = (t: ts.Type) => signatures(t).length > 0 || signatures(t, true).length > 0;

  // ---- what is hidden ----
  const functions: ts.Type[] = [], objects: ts.Type[] = [], only = new Set<ts.Symbol>(), lost = new Set<ts.Type>(); let all = false;
  const hide = (t: ts.Type): void => {
    t = bare(t); if (lost.has(t)) return; lost.add(t); if (t.isUnionOrIntersection()) return t.types.forEach(hide);
    if (t.flags & F.Instantiable) { const c = checker.getBaseConstraintOfType(t); if (!c || isVague(c)) all = true; else hide(c); return; } // `X` in `keep<X>(x: X)` is whatever anyone gives
    if (!(t.flags & F.Object) || isVague(t)) return; const g = [...signatures(t), ...signatures(t, true)]; (g.length ? functions : objects).push(t); inside(t, g);
  };
  const inside = (t: ts.Type, g: readonly ts.Signature[]): void => { g.forEach((x) => hide(result(x))); argsOf(t).forEach(hide); const each = t.getStringIndexType(); if (each) hide(each); if (!isOutside(t)) t.getProperties().forEach((p) => hide(of(p))); };

  // Is `t` an `o`? The names are looked at first, because that is quick, and there can be thousands of them
  const names = new Map<ts.Type, Map<string, ts.Symbol>>(), namesOf = (t: ts.Type): Map<string, ts.Symbol> => { let l = names.get(t); if (!l) names.set(t, l = new Map(t.getProperties().map((p) => [p.name, p]))); return l; }, isOwn = (p: ts.Symbol) => !!p.valueDeclaration && !!(ts.getCombinedModifierFlags(p.valueDeclaration) & (ts.ModifierFlags.Private | ts.ModifierFlags.Protected));
  const isOne = (t: ts.Type, o: ts.Type): boolean => t.symbol === o.symbol || ([...namesOf(o)].every(([name, p]) => { const q = namesOf(t).get(name); return q ? !isOwn(p) || q.valueDeclaration === p.valueDeclaration : !!(p.flags & ts.SymbolFlags.Optional); }) && fits(t, o));

  // ---- from one type to another ----
  const grown = new Set<ts.Type>(), set = new Set<string>(); let anyName = false; // lists that get something, and names that are set: `all.push(g)`, `x.hook = g` and `x[key] = g`
  const given = (g: ts.Signature, i: number): ts.Type | undefined => { const last = g.parameters.length - 1, p = g.parameters[Math.min(i, last)], d = p?.valueDeclaration; if (!p) return undefined; const t = of(p); if (!(d && ts.isParameter(d) && d.dotDotDotToken)) return i <= last ? t : undefined; return bare(argsOf(t)[checker.isTupleType(t) ? i - last : 0] ?? t.getNumberIndexType() ?? t); };
  const been = new Map<ts.Type, Set<ts.Type>>(), passed = new Set<ts.Type>();
  const pass = (from: ts.Type, to: ts.Type, depth = 0): void => {
    const s = bare(from), w = bare(to); if (s.flags & F.Object && !isOutside(s) && !isCalled(s)) passed.add(s); if (s === w || !(s.flags & (F.Object | F.UnionOrIntersection | F.Instantiable))) return; const had = been.get(s) ?? new Set(); been.set(s, had); if (had.has(w)) return; had.add(w);
    if (isVague(w)) return hide(s); if (isVague(s)) return; // that was hidden before
    if (s.isUnion()) return s.types.forEach((x) => pass(x, w, depth)); const can = w.isUnion() ? w.types.filter((x) => fits(s, x)) : []; if (can.length) return can.forEach((x) => pass(s, x, depth));
    if (depth > 6 || w.flags & F.TypeParameter || !fits(s, w) || (isCalled(s) && !isCalled(w))) return hide(s); // the last one is `const named: { name: string } = f`
    for (const made of [false, true]) { const own = signatures(s, made); if (own.length) for (const g of signatures(w, made)) {
      // whatever it is given under the new type has to be what it takes
      const takes = (x: ts.Signature) => !!x.typeParameters?.length || x.parameters.every((_, i) => { const [a, b] = [given(g, i), given(x, i)]; return !a || !b || (fits(a, b) && (!(a.flags & F.Any) || isVague(b))); }), x = own.find(takes); if (!x) hide(s);
      for (const y of x ? [x] : own) { y.parameters.forEach((_, i) => { const [a, b] = [given(g, i), given(y, i)]; if (a && b) pass(a, b, depth + 1); }); pass(result(y), result(g), depth + 1); }
    } }
    const grows = () => grown.has(w) || [...grown].some((l) => fits(w, l)), both = (x: ts.Type, y: ts.Type): void => { pass(x, y, depth + 1); if (x !== y && grows()) pass(y, x, depth + 1); };
    const [a, b] = [argsOf(s), argsOf(w)]; if (a.length && (s as ts.TypeReference).target === (w as ts.TypeReference).target) return a.forEach((x, i) => both(x, b[i]));
    if (isOutside(s) && isOutside(w)) { for (const x of a) for (const y of b) if (fits(x, y)) pass(x, y, depth + 1); return; } // a list as an `Iterable<unknown>`
    for (const q of w.getProperties()) { const p = checker.getPropertyOfType(s, q.name); if (!p) continue; pass(of(p), of(q), depth + 1); if (lost.has(of(p)) && !objects.includes(s)) objects.push(s); if ((anyName || set.has(q.name)) && !(q.flags & ts.SymbolFlags.Method)) pass(of(q), of(p), depth + 1); }
    const each = w.getStringIndexType(), own = s.getStringIndexType(); if (each) for (const p of s.getProperties()) pass(of(p), each, depth + 1); if (each && own) both(own, each);
  };

  // ---- each place where something gets another type ----
  const code = project.filter((f) => !f.isDeclarationFile);
  for (const f of code) walk(f, (n) => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && GROWS.test(n.expression.name.text)) grown.add(at(n.expression.expression));
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) { const to = strip(n.left); if (ts.isPropertyAccessExpression(to)) set.add(to.name.text); else if (ts.isElementAccessExpression(to)) { grown.add(at(to.expression)); if (ts.isStringLiteralLike(to.argumentExpression)) set.add(to.argumentExpression.text); else anyName = true; } }
  });
  const isPut = (e: ts.Node, p: ts.Node): boolean => {
    if (ts.isVariableDeclaration(p) || ts.isParameter(p) || ts.isPropertyDeclaration(p)) return p.initializer === e && !!(p.type ?? ts.getJSDocType(p)); if (ts.isBinaryExpression(p)) return p.right === e && p.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && p.operatorToken.kind <= ts.SyntaxKind.LastAssignment;
    if (ts.isReturnStatement(p) || (ts.isArrowFunction(p) && p.body === e)) { let g: ts.Node = p; while (!ts.isFunctionLike(g) && !ts.isSourceFile(g)) g = g.parent; return ts.isFunctionLike(g) && !!(g.type ?? ts.getJSDocReturnType(g)); }
    if (ts.isArrayLiteralExpression(p) || (ts.isPropertyAssignment(p) && p.initializer === e)) { let x: ts.Node = p; while (isLiteral(x) || ts.isPropertyAssignment(x) || ts.isParenthesizedExpression(x)) x = x.parent; return !(ts.isVariableDeclaration(x) && !x.type); } // not `const [a, b] = [f, g]`
    return ts.isJsxExpression(p) || ts.isYieldExpression(p) || (ts.isTemplateSpan(p) && ts.isTaggedTemplateExpression(p.parent.parent));
  };
  const put = (e: ts.Expression, to: ts.Type): void => {
    const x = strip(e), s = at(e); if ((ts.isArrowFunction(x) || ts.isFunctionExpression(x)) && s.symbol) { const had = functions.length; pass(s, to); if (functions.length > had && functions[had] === s) { functions.splice(had, 1); only.add(s.symbol); } return; } // only this one, and not all that are like it
    if (!isLiteral(x)) return pass(s, to); passed.add(s); const w = bare(to); if (isVague(w) || !fits(s, w)) return hide(s); if (!ts.isObjectLiteralExpression(x)) return; // nobody else has it yet. What is in there is looked at on its own
    const can = w.isUnion() ? w.types.filter((t) => fits(s, t)) : [w]; for (const m of x.properties) for (const t of can) { if (ts.isSpreadAssignment(m)) { pass(at(m.expression), t); continue; } if (ts.isPropertyAssignment(m)) continue; const p = m.name && checker.getSymbolAtLocation(m.name), q = p && checker.getPropertyOfType(t, p.name), to = q ? of(q) : t.getStringIndexType(); if (p && to) pass(of(p), to); }
  };
  for (const f of code) walk(f, (n) => {
    if (!n.parent || isType(n)) return; if (ts.isAsExpression(n) || ts.isTypeAssertionExpression(n)) return ts.isConstTypeReference(n.type) ? undefined : put(n.expression, at(n)); if (ts.isParenthesizedExpression(n) && /\.[cm]?jsx?$/.test(f.fileName)) return pass(at(n.expression), at(n)); // `/** @type {Hook} */ (f)`
    if (ts.isFunctionLike(n) && n.type && ts.isTypePredicateNode(n.type) && n.type.type) { const who = n.type.parameterName, p = n.parameters.find((x) => x.name.getText() === who.getText()); if (p) pass(at(p), at(n.type.type)); } // `(x): x is Hook` says it, and nobody checks that
    // `on(f: F): void; on(f: any) { … }`, and a class with `on(f: any)` that stands for one with `on(f: F)`
    if (ts.isFunctionLike(n) && (n as ts.FunctionLikeDeclaration).body && !ts.isArrowFunction(n) && !ts.isFunctionExpression(n)) for (const d of (ts.isConstructorDeclaration(n) ? n.parent.members.filter(ts.isConstructorDeclaration) : n.name ? checker.getSymbolAtLocation(n.name)?.declarations ?? [] : []) as ts.Declaration[]) {
      if (d === n || !ts.isFunctionLike(d) || (d as ts.FunctionLikeDeclaration).body) continue; d.parameters.forEach((p, i) => { const to = n.parameters[i]; if (to) pass(at(p), at(to)); else hide(at(p)); }); const [a, b] = [n, d].map((x) => checker.getSignatureFromDeclaration(x)); if (a && b) pass(result(a), result(b));
    }
    if (ts.isClassLike(n)) for (const h of n.heritageClauses ?? []) for (const x of h.types) pass(checker.getDeclaredTypeOfSymbol((n as unknown as { symbol: ts.Symbol }).symbol), at(x));
    if (ts.isIdentifier(n) && n.text === 'arguments') { let g: ts.Node = n; while (!ts.isSourceFile(g) && (!ts.isFunctionLike(g) || ts.isArrowFunction(g))) g = g.parent; if (ts.isFunctionLike(g)) g.parameters.forEach((x) => hide(at(x))); return; }
    if (ts.isThrowStatement(n)) return hide(at(n.expression)); if (!ts.isExpression(n)) return; const p = n.parent, isArgument = (ts.isCallExpression(p) || ts.isNewExpression(p)) && !!p.arguments?.includes(n); if (!isArgument && !isPut(n, p)) return;
    if (isArgument) { const d = checker.getResolvedSignature(p as ts.CallExpression)?.declaration; if (d && !mine.has(d.getSourceFile()) && (ONLY_LOOKS.test((d.parent as { name?: ts.Node }).name?.getText() ?? '') || /^(isArray|isPrototypeOf|hasOwn|keys|is)$/.test((d as { name?: ts.Node }).name?.getText() ?? ''))) return; }
    const e = ts.isSpreadElement(n) ? n.expression : n, to = checker.getContextualType(n); if (to) { if (e === n) put(n, to); else { const s = at(e), one = argsOf(s)[0] ?? s.getNumberIndexType(); if (one) pass(one, to); } } else if (isArgument) hide(at(e));
  });
  // `const named: Named = x`, and then `named as any`: the type `Named` is what was hidden, and with it all that went there
  const holds = [...passed].filter((t) => [...namesOf(t).values()].some((p) => of(p).flags & ~(F.StringLike | F.NumberLike | F.BigIntLike | F.BooleanLike | F.ESSymbolLike | F.Void | F.Undefined | F.Null | F.Never)));
  loaded.forEach(hide); for (let size = -1; size !== lost.size;) { size = lost.size; for (const s of holds) if (!lost.has(s) && objects.some((o) => isOne(s, o))) hide(s); }

  const shapes = [...new Map(functions.map((f) => [shapeOf(f), f])).values()];
  const known = [0, 1, 2].map(() => new Map<ts.Type, boolean>()), once = (k: number, t: ts.Type, f: () => boolean): boolean => { let x = known[k].get(t); if (x === undefined) known[k].set(t, x = f()); return x; };
  return {
    isFree: (f, open) => all || (!!f.symbol && only.has(f.symbol)) || once(open ? 1 : 0, f, () => [false, true].some((made) => signatures(f, made).length > 0 && shapes.some((x) => signatures(x, made).length > 0 && fitsCall(f, x, made, open)))),
    isFreeObject: (t) => all || once(2, t, () => objects.some((x) => isOne(t, x))),
  };
}
