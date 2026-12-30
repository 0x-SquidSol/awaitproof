// Turns functions that only work something out, in whole numbers (`bigint`), into Lean definitions that do the same.
// What isn't in the subset is an error here, with its place in the file: never skipped, never guessed.
//
//   node tool/formulas.ts examples/percolator/keeper.json
//
// A `bigint` becomes an `Int`: exact, of any size, and it may be negative. `a / b` rounds toward 0, as in JavaScript, and
// throws when b is 0. A function that could throw gives back an `Option`, and `none` means that it threw.
// A `number` may only be compared, or turned into a `bigint`, so its rounding never matters.
import fs from 'node:fs';
import path from 'node:path';
import ts from 'typescript';

type Config = {
  root: string; file: string; functions: string[]; namespace: string; out: string; imports: string[];
  records: Record<string, string>; // the name of a TypeScript type -> the Lean structure with the same fields
  from: string; // where the file comes from, for the first line of what is written
};
export class Refused extends Error {}
type Ty = 'big' | 'num' | 'bool' | { record: string } | { pair: Ty[] };
type E = { pre: string[]; s: string; ty: Ty };
type Fn = { name: string; params: { x: string; ty: Ty }[]; ret: Ty; throws: boolean };
type Env = Map<ts.Symbol, { s: string; ty: Ty }>;
const K = ts.SyntaxKind;

export function formulas(configPath: string, readSource: (file: string) => string | undefined = () => undefined): { lean: string; report: string[] } {
  const config: Config = JSON.parse(fs.readFileSync(configPath, 'utf8')), root = path.resolve(path.dirname(configPath), config.root), abs = (f: string) => path.resolve(root, f).replace(/\\/g, '/');
  const records = new Map(Object.entries(config.records));
  const options: ts.CompilerOptions = { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.NodeNext, moduleResolution: ts.ModuleResolutionKind.NodeNext, strict: true, noEmit: true, skipLibCheck: true, types: [] };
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
  const typeOf = (t: ts.Type, n: ts.Node): Ty => {
    const every = (f: number) => (t.isUnion() ? t.types : [t]).every((p) => p.flags & f);
    return every(ts.TypeFlags.BigIntLike) ? 'big' : every(ts.TypeFlags.NumberLike) ? 'num' : every(ts.TypeFlags.BooleanLike) ? 'bool' : stop(`the type ${checker.typeToString(t)} is outside the subset`, n);
  };
  const lean = (t: Ty): string => (t === 'bool' ? 'Bool' : typeof t === 'string' ? 'Int' : 'record' in t ? records.get(t.record)! : `(${t.pair.map(lean).join(' × ')})`);
  const same = (a: Ty, b: Ty) => JSON.stringify(a) === JSON.stringify(b);

  const defs: string[] = [], consts = new Map<ts.Symbol, { s: string; ty: Ty }>(), fns = new Map<ts.Symbol, Fn>(), busy = new Set<ts.Symbol>(), used = new Set<string>();
  const claim = (name: string, n: ts.Node) => { if (used.has(name)) stop(`two things are called ${name}`, n); used.add(name); return name; };
  let fresh = 0; const temp = () => `v${++fresh}`;
  const RESERVED = new Set(['at', 'by', 'do', 'else', 'end', 'from', 'fun', 'have', 'if', 'in', 'let', 'match', 'open', 'show', 'some', 'none', 'then', 'where', 'with']);
  const nameIn = (env: Env, text: string) => { const taken = new Set([...env.values()].map((v) => v.s)); let r = RESERVED.has(text) || /[^A-Za-z0-9_]/.test(text) ? text.replace(/\W/g, '_') + '_' : text; while (taken.has(r) || used.has(r)) r += "'"; return r; };

  const prop = (e: E): string => (e.ty === 'bool' ? (/^decide (.*)$/s.exec(e.s)?.[1] ?? `(${e.s} = true)`) : stop(`expected a test: ${e.s}`));
  const bool = (p: string, pre: string[]): E => ({ pre, s: `decide ${p}`, ty: 'bool' });
  // `body` as a block that gives back an Option
  const block = (lines: string[], last: string, pad: string) => (lines.length ? `(do\n${[...lines, `some ${last}`].map((l) => `${pad}  ${l.replace(/\n/g, '\n  ')}`).join('\n')})` : `(some ${last})`);
  const choose = (c: string, a: E, b: E, n: ts.Node, pre: string[]): E => {
    if (!same(a.ty, b.ty)) stop('the two sides are different kinds of value', n);
    if (!a.pre.length && !b.pre.length) return { pre, s: `(if ${c} then ${a.s} else ${b.s})`, ty: a.ty };
    const x = temp(); return { pre: [...pre, `let ${x} : ${lean(a.ty)} ← if ${c} then ${block(a.pre, a.s, '  ')} else ${block(b.pre, b.s, '  ')}`], s: x, ty: a.ty };
  };

  function expr(node: ts.Expression, env: Env): E {
    const e = strip(node);
    if (ts.isBigIntLiteral(e)) { const t = e.text.replace(/n$/, '').replace(/_/g, ''); return { pre: [], s: `(${BigInt(t)} : Int)`, ty: 'big' }; }
    if (ts.isNumericLiteral(e)) { const v = Number(e.text); if (!Number.isSafeInteger(v)) stop('only whole numbers', e); return { pre: [], s: `(${v} : Int)`, ty: 'num' }; }
    if (e.kind === K.TrueKeyword || e.kind === K.FalseKeyword) return { pre: [], s: e.kind === K.TrueKeyword ? 'true' : 'false', ty: 'bool' };
    if (ts.isIdentifier(e)) {
      const s = symbolOf(e), v = env.get(s) ?? consts.get(s); if (v) return { pre: [], ...v };
      const d = s.valueDeclaration;
      if (d && ts.isVariableDeclaration(d) && isConst(d) && d.initializer && ts.isSourceFile(d.parent.parent.parent)) {
        const t = expr(d.initializer, new Map()); if (t.pre.length) stop('a constant that could throw', d); const name = claim(d.name.getText(), d);
        defs.push(`/-- ${where(d)} -/\ndef ${name} : ${lean(t.ty)} := ${t.s}`); consts.set(s, { s: name, ty: t.ty }); return { pre: [], s: name, ty: t.ty };
      }
      return stop('this name is outside the subset', e);
    }
    if (ts.isPropertyAccessExpression(e) && !e.questionDotToken) {
      const b = expr(e.expression, env); if (typeof b.ty !== 'object' || !('record' in b.ty)) return stop('only the fields of a record can be read', e);
      const ty = typeOf(checker.getTypeAtLocation(e), e); if (ty !== 'big' && ty !== 'num') return stop('only the whole numbers of a record can be read', e);
      return { pre: b.pre, s: `(${b.s}.${e.name.text}.toNat : Int)`, ty };
    }
    if (ts.isPrefixUnaryExpression(e)) {
      const a = expr(e.operand, env);
      if (e.operator === K.MinusToken && a.ty === 'big') return { ...a, s: `(-${a.s})` };
      if (e.operator === K.ExclamationToken && a.ty === 'bool') return bool(`(¬ ${prop(a)})`, a.pre);
      return stop('this is outside the subset', e);
    }
    if (ts.isConditionalExpression(e)) { const c = expr(e.condition, env); if (c.ty !== 'bool') stop('a test has to be true or false', e.condition); return choose(prop(c), expr(e.whenTrue, env), expr(e.whenFalse, env), e, c.pre); }
    if (ts.isArrayLiteralExpression(e) && e.elements.length > 1) { const p = e.elements.map((x) => (ts.isSpreadElement(x) || ts.isOmittedExpression(x) ? stop('this list is outside the subset', x) : expr(x, env))); return { pre: p.flatMap((x) => x.pre), s: `(${p.map((x) => x.s).join(', ')})`, ty: { pair: p.map((x) => x.ty) } }; }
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
      const f = fn(s, e); if (args.length !== f.params.length) return stop('every argument has to be given', e);
      args.forEach((a, i) => { if (!same(a.ty, f.params[i].ty)) stop('an argument is of another kind than the function takes', e.arguments[i]); });
      const call = `(${[f.name, ...args.map((a) => (a.ty === 'bool' ? `(${a.s})` : a.s))].join(' ')})`; if (!f.throws) return { pre, s: call, ty: f.ret };
      const x = temp(); return { pre: [...pre, `let ${x} ← ${call}`], s: x, ty: f.ret };
    }
    return stop('this is outside the subset', e);
  }

  // The rest of a function, from these statements on, as a value with whatever has to be worked out first.
  type Body = { lines: string[]; end: { s: string; ty: Ty } | { c: string; a: Body; b: Body; ty: Ty } | { threw: true } };
  function body(list: readonly ts.Statement[], env: Env, at: ts.Node): Body {
    const [s, ...rest] = list; if (!s) return stop('this function can end without giving anything back', at);
    if (ts.isReturnStatement(s)) { const t = expr(s.expression ?? stop('a return without a value', s), env); return { lines: t.pre, end: { s: t.s, ty: t.ty } }; }
    if (ts.isThrowStatement(s)) return { lines: [], end: { threw: true } };
    if (ts.isBlock(s)) { if (rest.length && !leaves(s)) return stop('a block here is outside the subset', s); return body(s.statements, new Map(env), s); }
    if (ts.isIfStatement(s)) {
      if (!leaves(s.thenStatement)) return stop('an `if` has to end in a return or a throw', s);
      const c = expr(s.expression, env); if (c.ty !== 'bool') stop('a test has to be true or false', s.expression);
      const a = body([s.thenStatement], new Map(env), s), b = body(s.elseStatement ? [s.elseStatement, ...rest] : rest, new Map(env), s), ty = 'ty' in a.end ? a.end.ty : 'ty' in b.end ? b.end.ty : undefined;
      if (!ty) return { lines: c.pre, end: { threw: true } }; if ('ty' in b.end && !same(ty, b.end.ty)) stop('this function gives back different kinds of value', s);
      return { lines: c.pre, end: { c: prop(c), a, b, ty } };
    }
    if (ts.isVariableStatement(s)) {
      const lines: string[] = [];
      for (const d of s.declarationList.declarations) {
        if (!isConst(d) || !d.initializer) return stop('only `const` with a value', d);
        const t = expr(d.initializer, env); lines.push(...t.pre);
        if (ts.isIdentifier(d.name)) { const x = nameIn(env, d.name.text); lines.push(`let ${x} := ${t.s}`); env.set(symbolOf(d.name), { s: x, ty: t.ty }); }
        else if (ts.isArrayBindingPattern(d.name) && typeof t.ty === 'object' && 'pair' in t.ty && t.ty.pair.length === 2 && d.name.elements.length === 2) {
          const p = temp(), kinds = t.ty.pair; lines.push(`let ${p} := ${t.s}`);
          d.name.elements.forEach((el, i) => { if (ts.isOmittedExpression(el)) return; if (!ts.isIdentifier(el.name) || el.initializer || el.dotDotDotToken) stop('this is outside the subset', el); const x = nameIn(env, el.name.getText()); lines.push(`let ${x} := ${p}.${i + 1}`); env.set(symbolOf(el.name), { s: x, ty: kinds[i] }); });
        } else return stop('this is outside the subset', d);
      }
      const r = body(rest, env, at); return { ...r, lines: [...lines, ...r.lines] };
    }
    return stop(`${K[s.kind]} is outside the subset`, s);
  }
  const leaves = (s: ts.Statement): boolean => ts.isReturnStatement(s) || ts.isThrowStatement(s) || (ts.isBlock(s) && s.statements.length > 0 && leaves(s.statements.at(-1)!)) || (ts.isIfStatement(s) && !!s.elseStatement && leaves(s.thenStatement) && leaves(s.elseStatement));
  const throwing = (b: Body): boolean => 'threw' in b.end || b.lines.some((l) => l.includes('←')) || ('c' in b.end && (throwing(b.end.a) || throwing(b.end.b)));
  const write = (b: Body, some: boolean, pad: string): string => {
    const end = b.end, last = 'threw' in end ? 'none' : 'c' in end ? `if ${end.c} then${nested(end.a, some, pad)}\n${pad}else${nested(end.b, some, pad)}` : some ? `some ${end.s}` : end.s;
    return [...b.lines, last].map((l, i) => (i < b.lines.length ? pad + l.replace(/\n/g, '\n' + pad) : pad + l)).join('\n');
  };
  const nested = (b: Body, some: boolean, pad: string): string => (some && b.lines.length ? ' do' : '') + '\n' + write(b, some, pad + '  ');

  function fn(s: ts.Symbol, at: ts.Node): Fn {
    const had = fns.get(s); if (had) return had; if (busy.has(s)) return stop('a function that calls itself is outside the subset', at); busy.add(s);
    const d = s.valueDeclaration, f = d && ts.isVariableDeclaration(d) && isConst(d) && d.initializer ? strip(d.initializer) : d;
    if (!d || !f || !(ts.isFunctionDeclaration(f) || ts.isArrowFunction(f)) || !f.body || !ts.isSourceFile(ts.isFunctionDeclaration(f) ? f.parent : (d as ts.VariableDeclaration).parent.parent.parent)) return stop('this function is outside the subset', at);
    if (f.asteriskToken || f.modifiers?.some((m) => m.kind === K.AsyncKeyword) || f.typeParameters) return stop('this kind of function is outside the subset', f);
    const env: Env = new Map(), params = f.parameters.map((p) => { if (!ts.isIdentifier(p.name) || p.dotDotDotToken || p.initializer || p.questionToken) return stop('this parameter is outside the subset', p); const x = nameIn(env, p.name.text), named = p.type && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName) && !p.type.typeArguments ? p.type.typeName.text : '', ty: Ty = records.has(named) ? { record: named } : typeOf(checker.getTypeAtLocation(p), p); env.set(symbolOf(p.name), { s: x, ty }); return { x, ty }; });
    const b: Body = ts.isBlock(f.body) ? body(f.body.statements, env, f) : (({ pre, s, ty }) => ({ lines: pre, end: { s, ty } }))(expr(f.body, env));
    if (!('ty' in b.end)) return stop('this function always throws', f);
    const r: Fn = { name: claim(s.name, f), params, ret: b.end.ty, throws: throwing(b) };
    defs.push(`/-- ${where(d)} -/\ndef ${r.name} ${params.map((p) => `(${p.x} : ${lean(p.ty)})`).join(' ')} : ${r.throws ? `Option ${lean(r.ret)} := do` : `${lean(r.ret)} :=`}\n${write(b, r.throws, '  ')}`);
    busy.delete(s); fns.set(s, r); return r;
  }

  const top = file.statements.flatMap((x): (ts.FunctionDeclaration | ts.VariableDeclaration)[] => (ts.isFunctionDeclaration(x) ? [x] : ts.isVariableStatement(x) ? [...x.declarationList.declarations] : []));
  for (const name of config.functions) { const d = top.find((x) => x.name?.getText() === name) ?? stop(`no ${name} in ${config.file}`); fn(symbolOf(d.name!), d); }
  // a changed function would not be the one that was read
  const names = new Set([...fns.keys(), ...consts.keys()]);
  const look = (n: ts.Node): void => { if (ts.isBinaryExpression(n) && n.operatorToken.kind >= K.FirstAssignment && n.operatorToken.kind <= K.LastAssignment && ts.isIdentifier(n.left)) { const s = checker.getSymbolAtLocation(n.left); if (s && names.has(s)) stop('this is changed after it is made', n); } ts.forEachChild(n, look); }; look(file);
  const text = `/-\nMade by awaitproof from ${config.file}, ${config.from}. Don't change it by hand.\n-/\n${['Awaitproof.Big', ...config.imports].map((i) => `import ${i}`).join('\n')}\nset_option autoImplicit false\nset_option linter.unusedVariables false\nnamespace ${config.namespace}\nopen Awaitproof\n\n${defs.join('\n\n')}\n\nend ${config.namespace}\n`;
  return { lean: text, report: [`read from ${config.file}: ${[...fns.values()].map((f) => f.name).join(', ')}`, `could throw: ${[...fns.values()].filter((f) => f.throws).map((f) => f.name).join(', ') || 'none'}`] };
}

if (process.argv[1] && import.meta.filename === path.resolve(process.argv[1])) {
  const configPath = path.resolve(process.argv[2]);
  try {
    const { lean, report } = formulas(configPath), out = path.resolve(path.dirname(configPath), (JSON.parse(fs.readFileSync(configPath, 'utf8')) as Config).out);
    fs.writeFileSync(out, lean); console.log(report.join('\n'));
  } catch (e) { if (!(e instanceof Refused)) throw e; console.error('REFUSED ' + e.message); process.exit(1); }
}
