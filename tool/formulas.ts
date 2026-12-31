// Turns functions that only work something out, in whole numbers (`bigint`), into Lean definitions that do the same.
// They may read records, go through a list with `every`, `filter`, `find`, `map`, `flatMap`, `reduce` and `sort`, and look things up in a `Map` or a `Set`.
// What isn't in the subset is an error here, with its place in the file: never skipped, never guessed.
//
//   node tool/formulas.ts examples/percolator/keeper.json
//
// A `bigint` becomes an `Int`: exact, of any size, and it may be negative. `a / b` rounds toward 0, as in JavaScript, and
// throws when b is 0. A function that could throw gives back an `Option`, and `none` means that it threw.
// A `number` may only be compared, or turned into a `bigint`, so its rounding never matters. In Lean it is a whole number. That is right for a length
// and for the field of a record, which has an unsigned type in Lean, such as `UInt8`. But a function can also be called with `NaN` or `1.5`. So one that is
// given a `number` directly is refused, unless `wholeNumbers` says that it only gets whole ones. Then that is an assumption.
// A `Map` or a `Set` with texts as keys becomes a function from texts: nothing here changes one.
// `sort` changes its list, so it may only stand right behind `filter` or `map`, which make a new one. How an engine sorts is left
// open (`Js.Engine`): the order is known only once the comparison is proved to be consistent.
import fs from 'node:fs';
import path from 'node:path';
import ts from 'typescript';
import { changed, exportedElse, small, topNames, WORDS } from './names.ts';

type Config = {
  root: string; file: string; functions: string[]; namespace: string; out: string; imports: string[];
  records: Record<string, string>; // a TypeScript type, such as `Leg` or `At<Leg>` -> the Lean structure with the same fields
  // classes that aren't looked into. A method of one is a function that nothing is known about: it becomes a parameter. Only `=` says what
  // a method does: it gets another one, and says whether the two are equal.
  opaque?: Record<string, { lean: string; methods: Record<string, 'String' | '='> }>;
  modules?: Record<string, string>; // a package -> a file with the types of what is used from it
  wholeNumbers?: boolean; // the functions are never called with a `number` that isn't a whole one
  from: string; // where the file comes from, for the first line of what is written
};
export class Refused extends Error {}
type Ty = 'big' | 'num' | 'bool' | 'str' | 'set' | 'any' | 'null' | // `any`: of what the list `[]` is, nobody can tell. `null`: `null` itself, and `orNull` could be it
  { record: string } | { opaque: string } | { pair: Ty[] } | { list: Ty } | { map: Ty } | { opt: Ty } | { orNull: Ty } | { fields: [string, Ty][] } | { takes: Ty[]; gives: Ty; throws: boolean };
type E = { pre: string[]; s: string; ty: Ty };
type Fn = { name: string; params: { x: string; ty: Ty }[]; ret: Ty; throws: boolean; needs: string[] };
type Env = Map<ts.Symbol, { s: string; ty: Ty }>;
const K = ts.SyntaxKind;

export function formulas(configPath: string, readSource: (file: string) => string | undefined = () => undefined): { lean: string; report: string[] } {
  const config: Config = JSON.parse(fs.readFileSync(configPath, 'utf8')), root = path.resolve(path.dirname(configPath), config.root), abs = (f: string) => path.resolve(root, f).replace(/\\/g, '/');
  const records = new Map(Object.entries(config.records));
  const options: ts.CompilerOptions = { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.NodeNext, moduleResolution: ts.ModuleResolutionKind.NodeNext, strict: true, noEmit: true, skipLibCheck: true, types: [], paths: Object.fromEntries(Object.entries(config.modules ?? {}).map(([m, f]) => [m, [path.resolve(path.dirname(configPath), f).replace(/\\/g, '/')]])) };
  const host = ts.createCompilerHost(options), real = host.getSourceFile.bind(host);
  host.getSourceFile = (f, v, ...r) => { const text = readSource(path.relative(root, f).replace(/\\/g, '/')); return text === undefined ? real(f, v, ...r) : ts.createSourceFile(f, text, v, true); };
  const program = ts.createProgram([abs(config.file)], options, host), checker = program.getTypeChecker(), file = program.getSourceFile(abs(config.file));
  const where = (n: ts.Node) => { const f = n.getSourceFile(), { line } = f.getLineAndCharacterOfPosition(n.getStart()); return `${path.relative(root, f.fileName).replace(/\\/g, '/')}:${line + 1}`; };
  const stop = (why: string, n?: ts.Node): never => { throw new Refused(n ? `${where(n)}: ${why}\n    ${n.getText().split('\n')[0].slice(0, 140)}` : why); };
  if (!file) return stop(`no such file: ${config.file}`);
  const broken = program.getSyntacticDiagnostics(file)[0]; if (broken) stop(`not TypeScript: ${ts.flattenDiagnosticMessageText(broken.messageText, ' ')}`);

  const strip = (e: ts.Expression): ts.Expression => (ts.isParenthesizedExpression(e) || ts.isSatisfiesExpression(e) ? strip(e.expression) : e);
  const symbolOf = (n: ts.Node): ts.Symbol => { const s = checker.getSymbolAtLocation(n) ?? stop('this name leads nowhere', n); return s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s; };
  const isConst = (d: ts.VariableDeclaration) => ts.isVariableDeclarationList(d.parent) && !!(d.parent.flags & ts.NodeFlags.Const);
  const declared = (name: string) => { const s = checker.resolveName(name, file, ts.SymbolFlags.Type, false) ?? stop(`no type ${name} in ${config.file}`); return checker.getDeclaredTypeOfSymbol(s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s); };
  const recordTypes = new Map([...records.keys()].filter((name) => !name.includes('<')).map((name) => [declared(name), name]));
  const generic = [...records.keys()].filter((name) => name.includes('<')).map((name) => { const [, of, given] = /^(\w+)<(\w+)>$/.exec(name) ?? stop(`${name} is not a name, or a name with one type`); return { name, of: declared(of), given: declared(given) }; });
  const recordOf = (t: ts.Type) => { const target = (t as ts.TypeReference).target as ts.GenericType | undefined, one = target?.typeParameters?.length === 1 ? checker.getTypeArguments(t as ts.TypeReference)[0] : undefined; return one && target !== t ? generic.find((g) => g.of === target && g.given === one)?.name : undefined; };
  const typeOf = (t: ts.Type, n: ts.Node): Ty => {
    const no = () => stop(`the type ${checker.typeToString(t).slice(0, 100)} is outside the subset`, n), record = recordTypes.get(t) ?? recordOf(t); if (record) return { record };
    const parts = t.isUnion() ? t.types : [t], every = (f: number) => parts.every((p) => p.flags & f), args = () => checker.getTypeArguments(t as ts.TypeReference);
    if (every(ts.TypeFlags.BigIntLike)) return 'big'; if (every(ts.TypeFlags.NumberLike)) return 'num'; if (every(ts.TypeFlags.BooleanLike)) return 'bool'; if (every(ts.TypeFlags.StringLike)) return 'str';
    if (parts.some((p) => p.flags & ts.TypeFlags.Undefined)) { const rest = checker.getNonNullableType(t); return rest === t || parts.some((p) => p.flags & ts.TypeFlags.Null) ? no() : { opt: typeOf(rest, n) }; }
    if (parts.some((p) => p.flags & ts.TypeFlags.Null)) { const rest = checker.getNonNullableType(t); return rest === t || rest.flags & ts.TypeFlags.Never ? no() : { orNull: typeOf(rest, n) }; }
    const name = t.symbol?.name ?? '', library = t.symbol?.declarations?.every((d) => program.isSourceFileDefaultLibrary(d.getSourceFile()));
    if (config.opaque && Object.hasOwn(config.opaque, name) && !library) return { opaque: name };
    if (checker.isArrayType(t)) return { list: typeOf(args()[0], n) };
    if (library && (name === 'ReadonlyMap' || name === 'Map') && typeOf(args()[0], n) === 'str') return { map: typeOf(args()[1], n) };
    if (library && (name === 'ReadonlySet' || name === 'Set') && typeOf(args()[0], n) === 'str') return 'set';
    return no();
  };
  const lean = (t: Ty): string => (t === 'any' ? stop('nothing says what this empty list is of') : t === 'null' ? stop('nothing says what this `null` could be instead') : t === 'bool' ? 'Bool' : t === 'str' ? 'String' : t === 'set' ? '(String → Bool)' : typeof t === 'string' ? 'Int' : 'record' in t ? records.get(t.record)! : 'opaque' in t ? config.opaque![t.opaque].lean
    : 'takes' in t ? stop('a function can only be called') : 'list' in t ? `(List ${lean(t.list)})` : 'map' in t ? `(String → Option ${lean(t.map)})` : 'opt' in t ? `(Option ${lean(t.opt)})` : 'orNull' in t ? `(Option ${lean(t.orNull)})` : 'fields' in t ? `(${t.fields.map(([, f]) => lean(f)).join(' × ')})` : `(${t.pair.map(lean).join(' × ')})`);
  const isObject = (t: Ty) => t === 'set' || typeof t === 'object' && !('opt' in t) && !('orNull' in t) && !('takes' in t); // never false in a test, unlike 0 or ''
  // a record says itself, in Lean, what its numbers are
  const hasNumber = (t: Ty): boolean => t === 'num' || typeof t === 'object' && ('list' in t ? hasNumber(t.list) : 'map' in t ? hasNumber(t.map) : 'opt' in t ? hasNumber(t.opt) : 'orNull' in t ? hasNumber(t.orNull) : 'pair' in t ? t.pair.some(hasNumber) : 'fields' in t && t.fields.some(([, f]) => hasNumber(f)));
  const same = (a: Ty, b: Ty) => JSON.stringify(a) === JSON.stringify(b);
  // What two ways through the same code give, when it is the same kind of thing. `[]` goes with every list.
  const either = (a: Ty, b: Ty): Ty | undefined => {
    const null_ = (t: Ty) => t === 'null' || (typeof t === 'object' && 'orNull' in t), rest = (t: Ty) => (typeof t === 'object' && 'orNull' in t ? t.orNull : t);
    if (!same(a, b) && (null_(a) || null_(b))) { const ty = a === 'null' ? rest(b) : b === 'null' ? rest(a) : either(rest(a), rest(b)); return ty && !(typeof ty === 'object' && ('opt' in ty || 'takes' in ty)) ? { orNull: ty } : undefined; }
    const of = (t: Ty) => (typeof t === 'object' && 'list' in t ? t.list : undefined); return same(a, b) || (of(a) && of(b) === 'any') ? a : of(b) && of(a) === 'any' ? b : undefined;
  };
  // A value, where `ty` is what it is together with the other way: if that could be `null`, it says so.
  const fit = <V extends { s: string; ty: Ty }>(v: V, ty: Ty): V => (typeof ty === 'object' && 'orNull' in ty && !(typeof v.ty === 'object' && 'orNull' in v.ty) ? { ...v, s: v.ty === 'null' ? 'none' : `(some ${arg(v.s)})`, ty } : v);

  const defs: string[] = [], consts = new Map<ts.Symbol, { s: string; ty: Ty }>(), fns = new Map<ts.Symbol, Fn>(), busy = new Set<ts.Symbol>(), used = new Set<string>();
  const reserved = new Set([...WORDS, config.namespace, ...[...Object.values(config.records), ...Object.values(config.opaque ?? {}).map((o) => o.lean)].flatMap((x) => x.match(/[A-Za-z_]\w*/g) ?? [])]);
  const safe = (text: string) => (reserved.has(text) || /[^A-Za-z0-9_]/.test(text) || /^_+$/.test(text) ? text.replace(/[^A-Za-z0-9_]/g, '_') + '_' : text);
  const files = program.getSourceFiles().filter((f) => !program.isSourceFileDefaultLibrary(f));
  // What has a name at the top of any file: nothing inside a function gets the same name, so it can't hide it.
  const above = new Set(['engine', ...Object.values(config.opaque ?? {}).flatMap((o) => Object.keys(o.methods)), ...topNames(files)].map(safe));
  const claim = (text: string, n: ts.Node) => { const name = safe(text); if (used.has(name)) stop(`two things are called ${name}`, n); used.add(name); return name; };
  const needing: Map<string, string>[] = []; // the opaque methods that the function being read uses
  // It becomes a parameter of the function being read, so nothing in that function may have the same name.
  const need = (name: string, type: string, env: Env, n: ts.Node) => {
    if (safe(name) !== name) stop(`${name} is a word of Lean`, n); if (!opaqueMethods.has(name)) claim(name, n); if ([...env.values()].some((v) => v.s === name)) stop(`something else is called ${name} here`, n);
    opaqueMethods.set(name, type); (needing.at(-1) ?? stop('this is outside the subset', n)).set(name, type);
  };
  let fresh = 0; const temp = () => `v${small(++fresh)}`;
  const nameIn = (env: Env, text: string) => { const taken = new Set([...env.values()].map((v) => v.s)); let r = safe(text); while (taken.has(r) || above.has(r)) r += "'"; return r; };

  const prop = (e: E): string => (e.ty === 'bool' ? (/^decide (.*)$/s.exec(e.s)?.[1] ?? `(${e.s} = true)`) : stop(`expected a test: ${e.s}`));
  const arg = (s: string) => (s.startsWith('decide ') ? `(${s})` : s); // so that it can stand behind a function
  const bool = (p: string, pre: string[]): E => ({ pre, s: `decide ${p}`, ty: 'bool' });
  // `body` as a block that gives back an Option
  const block = (lines: string[], last: string, pad: string) => (lines.length ? `(do\n${[...lines, `some ${arg(last)}`].map((l) => `${pad}  ${l.replace(/\n/g, '\n  ')}`).join('\n')})` : `(some ${arg(last)})`);
  const choose = (c: string, a: E, b: E, n: ts.Node, pre: string[]): E => {
    const ty = either(a.ty, b.ty) ?? stop('the two sides are different kinds of value', n); a = fit(a, ty); b = fit(b, ty);
    if (!a.pre.length && !b.pre.length) return { pre, s: `(if ${c} then ${a.s} else ${b.s})`, ty };
    const x = temp(); return { pre: [...pre, `let ${x} : ${lean(ty)} ← if ${c} then ${block(a.pre, a.s, '  ')} else ${block(b.pre, b.s, '  ')}`], s: x, ty };
  };

  // An object that is made here, such as `{ p, result }`, is the values of its fields, in the order of their names.
  const field = (o: E, fields: [string, Ty][], name: ts.Node): E => { const i = fields.findIndex(([n]) => n === name.getText()); return i < 0 ? stop('there is no such field', name) : { pre: o.pre, s: fields.length === 1 ? o.s : o.s + '.2'.repeat(i) + (i < fields.length - 1 ? '.1' : ''), ty: fields[i][1] }; };
  // The field `name` of the record `b`, where `at` is what TypeScript knows the type of.
  const part = (b: E, name: string, at: ts.Node): E => {
    const ty = typeOf(checker.getTypeAtLocation(at), at); if (typeof ty === 'object' && ('list' in ty || 'opaque' in ty || 'record' in ty)) return { pre: b.pre, s: `${b.s}.${name}`, ty };
    if (ty !== 'big' && ty !== 'num') return stop('this field is outside the subset', at);
    return { pre: b.pre, s: `(${b.s}.${name}.toNat : Int)`, ty };
  };
  // Something that may be missing, tested by its name: `x ? … : …`, `x && …` or `!x`.
  const missing = (node: ts.Expression, env: Env): { o: E; of: Ty; x: ts.Identifier } | undefined => {
    const x = strip(node); if (!ts.isIdentifier(x)) return undefined; const o = expr(x, env); if (typeof o.ty !== 'object' || !('opt' in o.ty)) return undefined;
    return isObject(o.ty.opt) ? { o, of: o.ty.opt, x } : stop('this could be missing, or be 0 or empty', x);
  };
  // `x === null` or `x !== null`, where `x` is a name for something that could be `null`.
  const nullTest = (node: ts.Expression, env: Env): { o: E; of: Ty; x: ts.Identifier; is: boolean } | undefined => {
    const e = strip(node); if (!ts.isBinaryExpression(e) || ![K.EqualsEqualsEqualsToken, K.ExclamationEqualsEqualsToken].includes(e.operatorToken.kind) || strip(e.right).kind !== K.NullKeyword) return undefined;
    const x = strip(e.left); if (!ts.isIdentifier(x)) return stop('only a name can be compared with `null`', e); const o = expr(x, env);
    return typeof o.ty === 'object' && 'orNull' in o.ty ? { o, of: o.ty.orNull, x, is: e.operatorToken.kind === K.EqualsEqualsEqualsToken } : stop('this is never `null`', x);
  };
  const parts = (e: ts.ArrayLiteralExpression, env: Env): E[] => e.elements.map((x) => (ts.isSpreadElement(x) || ts.isOmittedExpression(x) ? stop('this list is outside the subset', x) : expr(x, env)));
  // A list with other lists in it: `[x, ...xs, ...(test ? [y] : [])]`.
  const joined = (e: ts.ArrayLiteralExpression, env: Env): E => {
    let all: Ty = { list: 'any' }; const pre: string[] = [], lists = e.elements.map((x) => {
      if (ts.isOmittedExpression(x)) return stop('this list is outside the subset', x); const v = expr(ts.isSpreadElement(x) ? x.expression : x, env); pre.push(...v.pre);
      if (ts.isSpreadElement(x) && (typeof v.ty !== 'object' || !('list' in v.ty))) return stop('only a list can be put into a list', x);
      all = either(all, ts.isSpreadElement(x) ? v.ty : { list: v.ty }) ?? stop('this list has different kinds of value in it', e); return ts.isSpreadElement(x) ? v.s : `[${v.s}]`;
    });
    return { pre, s: `(${lists.join(' ++ ')})`, ty: all };
  };
  // `[x, y, …]` as a list.
  const items = (e: ts.ArrayLiteralExpression, env: Env): E => {
    if (e.elements.some(ts.isSpreadElement)) return joined(e, env);
    const p = parts(e, env), of = p[0]?.ty ?? 'any'; if (p.some((x) => !same(x.ty, of))) return stop('this list has different kinds of value in it', e);
    return { pre: p.flatMap((x) => x.pre), s: `[${p.map((x) => x.s).join(', ')}]`, ty: { list: of } };
  };
  function expr(node: ts.Expression, env: Env): E {
    const e = strip(node);
    if (ts.isBigIntLiteral(e)) { const t = e.text.replace(/n$/, '').replace(/_/g, ''); return { pre: [], s: `(${BigInt(t)} : Int)`, ty: 'big' }; }
    if (e.kind === K.NullKeyword) return { pre: [], s: 'none', ty: 'null' };
    if (ts.isNumericLiteral(e)) { const v = Number(e.text); if (!Number.isSafeInteger(v)) stop('only whole numbers', e); return { pre: [], s: `(${v} : Int)`, ty: 'num' }; }
    if (e.kind === K.TrueKeyword || e.kind === K.FalseKeyword) return { pre: [], s: e.kind === K.TrueKeyword ? 'true' : 'false', ty: 'bool' };
    if (ts.isIdentifier(e)) {
      const s = symbolOf(e), v = env.get(s) ?? consts.get(s); if (v) return typeof v.ty === 'object' && 'takes' in v.ty ? stop('a function can only be called', e) : { pre: [], ...v };
      const d = s.valueDeclaration;
      if (d && ts.isVariableDeclaration(d) && isConst(d) && d.initializer && ts.isSourceFile(d.parent.parent.parent)) {
        const t = expr(d.initializer, new Map()); if (t.pre.length) stop('a constant that could throw', d); if (typeof t.ty !== 'string' || t.ty === 'set') stop('a constant with parts could be changed after it is made', d); const name = claim(s.name, d);
        defs.push(`/-- ${where(d)} -/\ndef ${name} : ${lean(t.ty)} := ${t.s}`); consts.set(s, { s: name, ty: t.ty }); return { pre: [], s: name, ty: t.ty };
      }
      return stop('this name is outside the subset', e);
    }
    if (ts.isPropertyAccessExpression(e) && !e.questionDotToken) {
      const b = expr(e.expression, env); if (typeof b.ty === 'object' && 'fields' in b.ty) return field(b, b.ty.fields, e.name);
      if (typeof b.ty === 'object' && 'list' in b.ty && e.name.text === 'length') return { pre: b.pre, s: `(${b.s}.length : Int)`, ty: 'num' };
      return typeof b.ty === 'object' && 'record' in b.ty ? part(b, e.name.text, e) : stop('only the fields of a record can be read', e);
    }
    if (ts.isPrefixUnaryExpression(e)) {
      const a = expr(e.operand, env);
      if (e.operator === K.MinusToken && (a.ty === 'big' || (a.ty === 'num' && ts.isNumericLiteral(strip(e.operand))))) return { ...a, s: `(-${a.s})` };
      if (e.operator === K.ExclamationToken && a.ty === 'bool') return bool(`(¬ ${prop(a)})`, a.pre);
      return stop('this is outside the subset', e);
    }
    if (ts.isConditionalExpression(e)) {
      const z = nullTest(e.condition, env), m = z ?? missing(e.condition, env), [yes, no] = z?.is ? [e.whenFalse, e.whenTrue] : [e.whenTrue, e.whenFalse]; if (!m) { const c = expr(e.condition, env); if (c.ty !== 'bool') stop('a test has to be true or false', e.condition); return choose(prop(c), expr(e.whenTrue, env), expr(e.whenFalse, env), e, c.pre); }
      const inner = new Map(env), x = nameIn(env, m.x.text); inner.set(symbolOf(m.x), { s: x, ty: m.of }); const a = expr(yes, inner), b = expr(no, env);
      if (a.pre.length || b.pre.length) return stop('this could throw, and that is outside the subset here', e); const ty = either(a.ty, b.ty) ?? stop('the two sides are different kinds of value', e);
      return { pre: [], s: `(match ${m.o.s} with | some ${x} => ${fit(a, ty).s} | none => ${fit(b, ty).s})`, ty };
    }
    if (ts.isObjectLiteralExpression(e) && e.properties.length) {
      const given = e.properties.map((p): [string, E] => {
        if (ts.isShorthandPropertyAssignment(p)) { const s = checker.getShorthandAssignmentValueSymbol(p) ?? stop('this name leads nowhere', p), v = env.get(s) ?? stop('this name is outside the subset', p); if (typeof v.ty === 'object' && 'takes' in v.ty) stop('a function can only be called', p); return [p.name.text, { pre: [], ...v }]; }
        if (!ts.isPropertyAssignment(p) || !ts.isIdentifier(p.name) || p.name.text === '__proto__') return stop('this object is outside the subset', p); return [p.name.text, expr(p.initializer, env)];
      });
      const sorted = [...given].sort(([a], [b]) => (a < b ? -1 : 1)); if (new Set(given.map(([n]) => n)).size !== given.length) return stop('a field is there twice', e);
      return { pre: given.flatMap(([, x]) => x.pre), s: sorted.length === 1 ? sorted[0][1].s : `(${sorted.map(([, x]) => x.s).join(', ')})`, ty: { fields: sorted.map(([n, x]) => [n, x.ty]) } };
    }
    if (ts.isArrayLiteralExpression(e)) { // `[]` and `[x]` are lists, and `[x, y]` is a pair, unless `items` takes it for a list
      if (e.elements.length < 2 || e.elements.some(ts.isSpreadElement)) return items(e, env); const p = parts(e, env);
      return { pre: p.flatMap((x) => x.pre), s: `(${p.map((x) => x.s).join(', ')})`, ty: { pair: p.map((x) => x.ty) } };
    }
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === K.AmpersandAmpersandToken) {
      const m = missing(e.left, env); if (m) {
        const inner = new Map(env), x = nameIn(env, m.x.text); inner.set(symbolOf(m.x), { s: x, ty: m.of }); const b = expr(e.right, inner);
        if (b.ty !== 'bool' || b.pre.length) return stop('this is outside the subset', e.right);
        return { pre: [], s: `(match ${m.o.s} with | some ${x} => ${b.s} | none => false)`, ty: 'bool' };
      }
    }
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === K.QuestionQuestionToken) { // `list[0] ?? null`
      const l = strip(e.left), at = ts.isElementAccessExpression(l) && !l.questionDotToken ? strip(l.argumentExpression) : undefined; if (!at || !ts.isNumericLiteral(at) || !/^\d{1,9}$/.test(at.text) || strip(e.right).kind !== K.NullKeyword) return stop('only `list[0] ?? null`, with some number', e);
      const o = expr((l as ts.ElementAccessExpression).expression, env); if (typeof o.ty !== 'object' || !('list' in o.ty)) return stop('this is outside the subset', e); const of = o.ty.list; if (typeof of === 'object' && ('opt' in of || 'orNull' in of)) return stop('this could be there, and be nothing', l);
      return { pre: o.pre, s: `${o.s}[${Number(at.text)}]?`, ty: { orNull: of } };
    }
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind, a = expr(e.left, env), b = expr(e.right, env), pre = [...a.pre, ...b.pre], both = (t: Ty) => a.ty === t && b.ty === t;
      if (op === K.AmpersandAmpersandToken || op === K.BarBarToken) {
        if (!both('bool')) return stop('both sides have to be true or false', e);
        const and = op === K.AmpersandAmpersandToken; if (!b.pre.length) return bool(`(${prop(a)} ${and ? '∧' : '∨'} ${prop(b)})`, a.pre);
        const known: E = { pre: [], s: and ? 'false' : 'true', ty: 'bool' }; return and ? choose(prop(a), b, known, e, a.pre) : choose(prop(a), known, b, e, a.pre);
      }
      const cmp = ({ [K.LessThanToken]: '<', [K.LessThanEqualsToken]: '≤', [K.GreaterThanToken]: '>', [K.GreaterThanEqualsToken]: '≥', [K.EqualsEqualsEqualsToken]: '=', [K.ExclamationEqualsEqualsToken]: '≠' } as Record<number, string>)[op];
      if (cmp && (both('big') || both('num'))) return bool(`(${a.s} ${cmp} ${b.s})`, pre);
      const sign = ({ [K.PlusToken]: '+', [K.MinusToken]: '-', [K.AsteriskToken]: '*' } as Record<number, string>)[op];
      if (sign && both('big')) return { pre, s: `(${a.s} ${sign} ${b.s})`, ty: 'big' };
      if (op === K.SlashToken && both('big')) { const x = temp(); return { pre: [...pre, `let ${x} ← Big.div ${a.s} ${b.s}`], s: x, ty: 'big' }; }
      if (op === K.LessThanLessThanToken && ts.isBigIntLiteral(strip(e.left)) && ts.isBigIntLiteral(strip(e.right))) { const by = BigInt((strip(e.right) as ts.BigIntLiteral).text.replace(/n$/, '').replace(/_/g, '')); if (by > 512n) stop('a shift that large is outside the subset', e); return { pre, s: `(${a.s} * 2 ^ ${by})`, ty: 'big' }; }
      return stop('this is outside the subset', e);
    }
    if (ts.isCallExpression(e) && !e.questionDotToken && ts.isIdentifier(e.expression)) {
      if (e.arguments.some(ts.isSpreadElement)) return stop('spread arguments are outside the subset', e);
      const s = symbolOf(e.expression), args = e.arguments.map((a) => expr(a, env)), pre = args.flatMap((a) => a.pre);
      if (e.expression.text === 'BigInt' && s.declarations?.every((d) => program.isSourceFileDefaultLibrary(d.getSourceFile()))) return args.length === 1 && (args[0].ty === 'num' || args[0].ty === 'big') ? { pre, s: args[0].s, ty: 'big' } : stop('this is outside the subset', e);
      const local = env.get(s); if (local) { // a function made inside this one
        const { ty } = local; if (typeof ty !== 'object' || !('takes' in ty)) return stop('this is outside the subset', e);
        if (args.length !== ty.takes.length) return stop('every argument has to be given', e); args.forEach((a, i) => { if (!same(a.ty, ty.takes[i])) stop('an argument is of another kind than the function takes', e.arguments[i]); });
        const call = `(${[local.s, ...args.map((a) => arg(a.s))].join(' ')})`; if (!ty.throws) return { pre, s: call, ty: ty.gives };
        const x = temp(); return { pre: [...pre, `let ${x} ← ${call}`], s: x, ty: ty.gives };
      }
      const f = fn(s, e); if (args.length > f.params.length) return stop('there are more arguments than the function takes', e); for (const p of f.params.slice(args.length)) { if (typeof p.ty !== 'object' || !('opt' in p.ty)) return stop('every argument has to be given', e); args.push({ pre: [], s: 'none', ty: p.ty }); }
      for (const n of f.needs) need(n, opaqueMethods.get(n)!, env, e);
      args.forEach((a, i) => { if (!same(a.ty, f.params[i].ty)) stop('an argument is of another kind than the function takes', e.arguments[i]); });
      const call = `(${[f.name, ...f.needs, ...args.map((a) => arg(a.s))].join(' ')})`; if (!f.throws) return { pre, s: call, ty: f.ret };
      const x = temp(); return { pre: [...pre, `let ${x} ← ${call}`], s: x, ty: f.ret };
    }
    if (ts.isCallExpression(e) && !e.questionDotToken && ts.isPropertyAccessExpression(e.expression) && !e.expression.questionDotToken) {
      const on = strip(e.expression.expression), o = ts.isArrayLiteralExpression(on) ? items(on, env) : expr(on, env), name = e.expression.name.text, [given] = e.arguments; if (typeof o.ty === 'string' && o.ty !== 'set') return stop('this is outside the subset', e);
      if (typeof o.ty === 'object' && 'opaque' in o.ty) {
        const of = config.opaque![o.ty.opaque]; if (!Object.hasOwn(of.methods, name)) return stop('this method is outside the subset', e);
        if (of.methods[name] === '=') { const b = e.arguments.length === 1 && !ts.isSpreadElement(given) ? expr(given, env) : stop('this method takes one argument', e); return same(o.ty, b.ty) ? bool(`(${o.s} = ${b.s})`, [...o.pre, ...b.pre]) : stop('these two are different kinds of value', e); }
        if (given) return stop('this method is outside the subset', e);
        const type = `${of.lean} → ${of.methods[name]}`; if ((opaqueMethods.get(name) ?? type) !== type) return stop('two classes have a method with this name', e);
        need(name, type, env, e); return { pre: o.pre, s: `(${name} ${o.s})`, ty: 'str' };
      }
      if (typeof o.ty === 'object' && 'list' in o.ty) {
        const f = given && strip(given), of = o.ty.list; if (!f || !ts.isArrowFunction(f)) return stop('this is outside the subset', e);
        if (name === 'reduce') {
          const start = expr(e.arguments[1] ?? stop('`reduce` needs a value to start with', e), env), { xs, b, ty } = lambda(f, [start.ty, of], env); if (e.arguments.length !== 2 || !same(ty, start.ty)) return stop('this function has to give back what it started with', f);
          const v = temp(); return { pre: [...o.pre, ...start.pre, `let ${v} ← Js.reduce (fun ${xs.join(' ')} => do\n${write(b, true, '    ')}) ${arg(start.s)} ${o.s}`], s: v, ty };
        }
        if (e.arguments.length !== 1) return stop('this is outside the subset', e);
        if (name === 'every' || name === 'filter') {
          const { xs, b, ty } = lambda(f, [of], env); if (ty !== 'bool') return stop('this function has to give back true or false', f);
          const v = temp(); return { pre: [...o.pre, `let ${v} ← Js.${name} (fun ${xs[0]} => do\n${write(b, true, '    ')}) ${o.s}`], s: v, ty: name === 'every' ? 'bool' : o.ty };
        }
        if (name === 'find') {
          const { xs, b, ty } = lambda(f, [of], env); if (ty !== 'bool') return stop('this function has to give back true or false', f); if (!isObject(of)) return stop('what it finds could be 0 or empty', e);
          const v = temp(); return { pre: [...o.pre, `let ${v} ← Js.find (fun ${xs[0]} => do\n${write(b, true, '    ')}) ${o.s}`], s: v, ty: { opt: of } };
        }
        if (name === 'map') {
          const { xs, b, ty } = lambda(f, [of], env), v = temp();
          return { pre: [...o.pre, `let ${v} ← Js.map (fun ${xs[0]} => do\n${write(b, true, '    ')}) ${o.s}`], s: v, ty: { list: ty } };
        }
        if (name === 'flatMap') {
          const { xs, b, ty } = lambda(f, [of], env); if (typeof ty !== 'object' || !('list' in ty)) return stop('this function has to give back a list', f); if (ty.list === 'any') return stop('nothing says what this empty list is of', f);
          const v = temp(); return { pre: [...o.pre, `let ${v} ← Js.flatMap (fun ${xs[0]} => do\n${write(b, true, '    ')}) ${o.s}`], s: v, ty };
        }
        if (name === 'sort') {
          const list = strip(e.expression.expression); if (!ts.isCallExpression(list) || !ts.isPropertyAccessExpression(list.expression) || !['filter', 'map'].includes(list.expression.name.text)) return stop('`sort` changes the list, so it may only stand right behind `filter` or `map`', e);
          const { xs, b, ty } = lambda(f, [of, of], env); if (ty !== 'num' || throwing(b)) return stop('this function has to give back a number, and never throw', f);
          need('engine', 'Js.Engine', env, e);
          const v = temp(); return { pre: [...o.pre, `let ${v} := engine.sort (fun ${xs.join(' ')} =>\n${write(b, false, '    ')}) ${o.s}`], s: v, ty: o.ty };
        }
        return stop('this is outside the subset', e);
      }
      if (e.arguments.length !== 1) return stop('this is outside the subset', e);
      const k = expr(given, env); if (k.ty !== 'str') return stop('the key has to be a text', given);
      if (o.ty === 'set' && name === 'has') return { pre: [...o.pre, ...k.pre], s: `(${o.s} ${k.s})`, ty: 'bool' };
      if (typeof o.ty === 'object' && 'map' in o.ty && name === 'get') return { pre: [...o.pre, ...k.pre], s: `(${o.s} ${k.s})`, ty: { opt: o.ty.map } };
    }
    return stop('this is outside the subset', e);
  }
  const opaqueMethods = new Map<string, string>();
  // A function inside another: it sees the names around it, which never change.
  function lambda(f: ts.ArrowFunction, kinds: Ty[], env: Env): { xs: string[]; b: Body; ty: Ty } {
    if (f.modifiers || f.typeParameters || f.parameters.length !== kinds.length) return stop('this kind of function is outside the subset', f);
    const inner: Env = new Map(env), parts: string[] = [], xs = f.parameters.map((p, i) => {
      if (p.initializer || p.dotDotDotToken || p.questionToken) return stop('this parameter is outside the subset', p); const kind = kinds[i];
      if (ts.isObjectBindingPattern(p.name) && typeof kind === 'object' && ('fields' in kind || 'record' in kind)) { // `({ p }) => …`
        const o = temp(); for (const el of p.name.elements) {
          if (!ts.isIdentifier(el.name) || el.initializer || el.dotDotDotToken || (el.propertyName && !ts.isIdentifier(el.propertyName))) return stop('this parameter is outside the subset', el);
          const x = nameIn(inner, el.name.text), name = el.propertyName ?? el.name, all: E = { pre: [], s: o, ty: kind }, value = 'fields' in kind ? field(all, kind.fields, name) : part(all, name.getText(), el.name); parts.push(`let ${x} := ${value.s}`); inner.set(symbolOf(el.name), { s: x, ty: value.ty });
        }
        return o;
      }
      if (!ts.isIdentifier(p.name)) return stop('this parameter is outside the subset', p); const x = nameIn(inner, p.name.text); inner.set(symbolOf(p.name), { s: x, ty: kinds[i] }); return x; });
    const b = bodyOf(f, inner); b.lines.unshift(...parts); return 'ty' in b.end ? { xs, b, ty: b.end.ty } : stop('this function always throws', f);
  }

  // The rest of a function, from these statements on, as a value with whatever has to be worked out first.
  type Body = { lines: string[]; end: { s: string; ty: Ty } | { c: string; a: Body; b: Body; ty: Ty } | { missing: string; x: string; a: Body; b: Body; ty: Ty } | { threw: true } };
  const fitAll = (b: Body, ty: Ty): Body => { const end = b.end; return { ...b, end: 'threw' in end ? end : 'a' in end ? { ...end, a: fitAll(end.a, ty), b: fitAll(end.b, ty), ty } : fit(end, ty) }; };
  const bodyOf = (f: ts.FunctionDeclaration | ts.ArrowFunction, env: Env): Body => (ts.isBlock(f.body!) ? body(f.body.statements, env, f) : (({ pre, s, ty }) => ({ lines: pre, end: { s, ty } }))(expr(f.body as ts.Expression, env)));
  // What kind of value two ways through a function give, if they don't both throw.
  const gives = (a: Body, b: Body, at: ts.Node): Ty | undefined => { const [x, y] = [a, b].map((b) => ('ty' in b.end ? b.end.ty : undefined)); return x && y ? either(x, y) ?? stop('this function gives back different kinds of value', at) : x ?? y; };
  function body(list: readonly ts.Statement[], env: Env, at: ts.Node): Body {
    const [s, ...rest] = list; if (!s) return stop('this function can end without giving anything back', at);
    if (ts.isReturnStatement(s)) { const t = expr(s.expression ?? stop('a return without a value', s), env); return { lines: t.pre, end: { s: t.s, ty: t.ty } }; }
    if (ts.isThrowStatement(s)) return { lines: [], end: { threw: true } };
    if (ts.isBlock(s)) { if (rest.length && !leaves(s)) return stop('a block here is outside the subset', s); return body(s.statements, new Map(env), s); }
    if (ts.isIfStatement(s)) {
      if (!leaves(s.thenStatement)) return stop('an `if` has to end in a return or a throw', s);
      const test = strip(s.expression), z = nullTest(test, env); if (z && !z.is) return stop('only `=== null` here', test); const m = z ?? (ts.isPrefixUnaryExpression(test) && test.operator === K.ExclamationToken ? missing(test.operand, env) : undefined);
      if (m) { // `if (!x) return …` or `if (x === null) return …`: after it, x is there
        if (s.elseStatement) return stop('an `else` here is outside the subset', s);
        const inner = new Map(env), x = nameIn(env, m.x.text); inner.set(symbolOf(m.x), { s: x, ty: m.of }); const a = body([s.thenStatement], new Map(env), s), b = body(rest, inner, s), ty = gives(a, b, s);
        if (!ty) return { lines: [], end: { threw: true } };
        return { lines: [], end: { missing: m.o.s, x, a: fitAll(a, ty), b: fitAll(b, ty), ty } };
      }
      const c = expr(s.expression, env); if (c.ty !== 'bool') stop('a test has to be true or false', s.expression);
      const a = body([s.thenStatement], new Map(env), s), b = body(s.elseStatement ? [s.elseStatement, ...rest] : rest, new Map(env), s), ty = gives(a, b, s);
      if (!ty) return { lines: c.pre, end: { threw: true } };
      return { lines: c.pre, end: { c: prop(c), a: fitAll(a, ty), b: fitAll(b, ty), ty } };
    }
    if (ts.isVariableStatement(s)) {
      const lines: string[] = [];
      for (const d of s.declarationList.declarations) {
        if (!isConst(d) || !d.initializer) return stop('only `const` with a value', d);
        const f = strip(d.initializer); if (ts.isArrowFunction(f)) {
          const takes = f.parameters.map((p) => typeOf(checker.getTypeAtLocation(p.name), p)), { xs, b, ty } = lambda(f, takes, env), throws = throwing(b), x = nameIn(env, (d.name as ts.Identifier).text);
          lines.push(`let ${x} : ${[...takes, ty].map(lean).slice(0, -1).join(' → ')} → ${throws ? 'Option ' : ''}${lean(ty)} := fun ${xs.join(' ')} =>${throws ? ' do' : ''}\n${write(b, throws, '  ')}`); env.set(symbolOf(d.name), { s: x, ty: { takes, gives: ty, throws } }); continue;
        }
        const t = expr(d.initializer, env); lines.push(...t.pre);
        if (ts.isIdentifier(d.name)) { const x = nameIn(env, d.name.text); lines.push(`let ${x} := ${t.s}`); env.set(symbolOf(d.name), { s: x, ty: t.ty }); }
        else if (ts.isArrayBindingPattern(d.name) && typeof t.ty === 'object' && 'pair' in t.ty && t.ty.pair.length === 2 && d.name.elements.length === 2) {
          const p = temp(), kinds = t.ty.pair; lines.push(`let ${p} := ${t.s}`);
          d.name.elements.forEach((el, i) => { if (ts.isOmittedExpression(el)) return; if (!ts.isIdentifier(el.name) || el.initializer || el.dotDotDotToken) stop('this is outside the subset', el); const x = nameIn(env, (el.name as ts.Identifier).text); lines.push(`let ${x} := ${p}.${i + 1}`); env.set(symbolOf(el.name), { s: x, ty: kinds[i] }); });
        } else return stop('this is outside the subset', d);
      }
      const r = body(rest, env, at); return { ...r, lines: [...lines, ...r.lines] };
    }
    return stop(`${K[s.kind]} is outside the subset`, s);
  }
  const leaves = (s: ts.Statement): boolean => ts.isReturnStatement(s) || ts.isThrowStatement(s) || (ts.isBlock(s) && s.statements.length > 0 && leaves(s.statements.at(-1)!)) || (ts.isIfStatement(s) && !!s.elseStatement && leaves(s.thenStatement) && leaves(s.elseStatement));
  const throwing = (b: Body): boolean => 'threw' in b.end || b.lines.some((l) => l.includes('←')) || ('a' in b.end && (throwing(b.end.a) || throwing(b.end.b)));
  const write = (b: Body, some: boolean, pad: string): string => {
    const end = b.end, last = 'threw' in end ? 'none' : 'missing' in end ? `match ${end.missing} with\n${pad}| none =>${nested(end.a, some, pad)}\n${pad}| some ${end.x} =>${nested(end.b, some, pad)}` : 'c' in end ? `if ${end.c} then${nested(end.a, some, pad)}\n${pad}else${nested(end.b, some, pad)}` : some ? `some ${arg(end.s)}` : end.s;
    return [...b.lines, last].map((l, i) => (i < b.lines.length ? pad + l.replace(/\n/g, '\n' + pad) : pad + l)).join('\n');
  };
  const nested = (b: Body, some: boolean, pad: string): string => (some && b.lines.length ? ' do' : '') + '\n' + write(b, some, pad + '  ');

  function fn(s: ts.Symbol, at: ts.Node): Fn {
    const had = fns.get(s); if (had) return had; if (busy.has(s)) return stop('a function that calls itself is outside the subset', at); busy.add(s);
    if (s.declarations?.length !== 1) return stop('this function is outside the subset: it is declared more than once', at); const d = s.valueDeclaration, f = d && ts.isVariableDeclaration(d) && isConst(d) && d.initializer ? strip(d.initializer) : d;
    if (!d || !f || !(ts.isFunctionDeclaration(f) || ts.isArrowFunction(f)) || !f.body || !ts.isSourceFile(ts.isFunctionDeclaration(f) ? f.parent : (d as ts.VariableDeclaration).parent.parent.parent)) return stop('this function is outside the subset', at);
    if (f.asteriskToken || f.modifiers?.some((m) => m.kind === K.AsyncKeyword) || f.typeParameters) return stop('this kind of function is outside the subset', f);
    needing.push(new Map()); const env: Env = new Map(), params = f.parameters.map((p) => { if (!ts.isIdentifier(p.name) || p.dotDotDotToken || p.initializer) return stop('this parameter is outside the subset', p); const x = nameIn(env, p.name.text), ty = typeOf(checker.getTypeAtLocation(p.name), p); env.set(symbolOf(p.name), { s: x, ty }); return { x, ty }; });
    const b = bodyOf(f, env), needs = [...needing.pop()!];
    if (!('ty' in b.end)) return stop('this function always throws', f);
    const r: Fn = { name: claim(s.name, f), params, ret: b.end.ty, throws: throwing(b), needs: needs.map(([n]) => n) };
    defs.push(`/-- ${where(d)} -/\ndef ${r.name} ${needs.map(([n, t]) => `(${n} : ${t}) `).join('')}${params.map((p) => `(${p.x} : ${lean(p.ty)})`).join(' ')} : ${r.throws ? `Option ${lean(r.ret)} := do` : `${lean(r.ret)} :=`}\n${write(b, r.throws, '  ')}`);
    busy.delete(s); fns.set(s, r); return r;
  }

  const top = file.statements.flatMap((x): (ts.FunctionDeclaration | ts.VariableDeclaration)[] => (ts.isFunctionDeclaration(x) ? [x] : ts.isVariableStatement(x) ? [...x.declarationList.declarations] : []));
  for (const name of config.functions) { const d = top.find((x) => x.name?.getText() === name) ?? stop(`no ${name} in ${config.file}`); if (exportedElse(d.getSourceFile(), checker, name, symbolOf(d.name!))) stop(`other files get something else as ${name}`, d); const { params } = fn(symbolOf(d.name!), d);
    if (!config.wholeNumbers && params.some((p) => hasNumber(p.ty))) stop(`${name} is given a \`number\`, which could be NaN or 1.5. If it is always a whole number, say so with \`"wholeNumbers": true\` in the settings`, d); }
  // a changed function would not be the one that was read
  const names = new Set([...fns.keys(), ...consts.keys()]);
  changed(files, checker, names, (n) => stop('this is changed after it is made', n));
  const text = `/-\nMade by awaitproof from ${config.file}, ${config.from}. Don't change it by hand.\n-/\n${['Awaitproof.Big', 'Awaitproof.Js', ...config.imports].map((i) => `import ${i}`).join('\n')}\nset_option autoImplicit false\nset_option linter.unusedVariables false\nnamespace ${config.namespace}\nopen Awaitproof\n\n${defs.join('\n\n')}\n\nend ${config.namespace}\n`;
  return { lean: text, report: [`read from ${config.file}: ${[...fns.values()].map((f) => f.name).join(', ')}`, `could throw: ${[...fns.values()].filter((f) => f.throws).map((f) => f.name).join(', ') || 'none'}`] };
}

if (process.argv[1] && import.meta.filename === path.resolve(process.argv[1])) {
  const configPath = path.resolve(process.argv[2]);
  try {
    const { lean, report } = formulas(configPath), out = path.resolve(path.dirname(configPath), (JSON.parse(fs.readFileSync(configPath, 'utf8')) as Config).out);
    fs.writeFileSync(out, lean); console.log(report.join('\n'));
  } catch (e) { fs.rmSync(path.resolve(path.dirname(configPath), JSON.parse(fs.readFileSync(configPath, 'utf8')).out), { force: true }); if (!(e instanceof Refused)) throw e; console.error('REFUSED ' + e.message); process.exit(1); } // an old translation must not stay and look like this one
}
