// Turns functions that read a record from bytes into Lean, also when they are built from tables ("this field is a u64 at 280").
//
//   node tool/records.ts examples/percolator/records.json
//
// It runs the TypeScript itself, with everything known except the bytes: tables, sizes, loops and `switch` are worked out here,
// and what is left is a list of reads. What isn't in the subset is an error here, with its place in the file: never guessed.
//
// A read outside the bytes throws, as in Node, so a reader gives back an `Option`, and `none` means that it threw. What a class
// makes of bytes (`new PublicKey(…)`) isn't looked into: it becomes a parameter, that may throw too. That it depends on nothing but
// these bytes, and doesn't change them, is assumed.
import fs from 'node:fs';
import path from 'node:path';
import ts from 'typescript';
import { exportedElse, small, WORDS } from './names.ts';
import { Refused } from './formulas.ts';

type Config = {
  root: string; file: string; namespace: string; out: string; imports: string[]; from: string;
  functions: Record<string, { gives: string; lists?: Record<string, string> }>; // the Lean structure of what it gives back, and of the elements of its lists: without defaults, or a field that is missing isn't noticed
  made: { class: string; lean: string }; // a class that is made from bytes
  modules?: Record<string, string>; // a package -> a file with the types of what is used from it
};
// What is known (`plain` is a value that is known not to be an object, and no more), and what is only known in Lean: bytes, numbers and keys that were read, tests, and lists of which some elements are left out.
type Fn = ts.ArrowFunction | ts.FunctionDeclaration;
type Unknown = 'bytes' | 'size' | 'text' | 'UInt8' | 'UInt16' | 'UInt32' | 'UInt64' | 'made' | 'test';
type V = { num: number } | { str: string } | { bool: boolean } | { list: V[] } | { obj: Map<string, V> } | { fn: Fn; env: Env } | { nothing: true } | { plain: true } | { is: Unknown; s: string } | { kept: { test: string; of: V }[] };
type Env = Map<ts.Symbol, V>;
const K = ts.SyntaxKind, COUNTS = new Set([K.PlusToken, K.MinusToken, K.AsteriskToken, K.LessThanToken, K.LessThanEqualsToken, K.GreaterThanToken, K.GreaterThanEqualsToken, K.EqualsEqualsEqualsToken, K.ExclamationEqualsEqualsToken]);
const READS: Record<string, [as: Unknown, name: string]> = { readUInt8: ['UInt8', 'read8'], readUInt16LE: ['UInt16', 'read16'], readUInt32LE: ['UInt32', 'read32'], readBigUInt64LE: ['UInt64', 'read64'] };

export function records(configPath: string, readSource: (file: string) => string | undefined = () => undefined): { lean: string; report: string[] } {
  const config: Config = JSON.parse(fs.readFileSync(configPath, 'utf8')), root = path.resolve(path.dirname(configPath), config.root), abs = (f: string) => path.resolve(root, f).replace(/\\/g, '/');
  const options: ts.CompilerOptions = { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.NodeNext, moduleResolution: ts.ModuleResolutionKind.NodeNext, strict: true, noEmit: true, skipLibCheck: true, types: [], paths: Object.fromEntries(Object.entries(config.modules ?? {}).map(([m, f]) => [m, [path.resolve(path.dirname(configPath), f).replace(/\\/g, '/')]])) };
  const host = ts.createCompilerHost(options), real = host.getSourceFile.bind(host);
  host.getSourceFile = (f, v, ...r) => { const text = readSource(path.relative(root, f).replace(/\\/g, '/')); return text === undefined ? real(f, v, ...r) : ts.createSourceFile(f, text, v, true); };
  const program = ts.createProgram([abs(config.file)], options, host), checker = program.getTypeChecker(), file = program.getSourceFile(abs(config.file));
  const where = (n: ts.Node) => { const f = n.getSourceFile(), { line } = f.getLineAndCharacterOfPosition(n.getStart()); return `${path.relative(root, f.fileName).replace(/\\/g, '/')}:${line + 1}`; };
  const stop = (why: string, n?: ts.Node): never => { throw new Refused(n ? `${where(n)}: ${why}\n    ${n.getText().split('\n')[0].slice(0, 140)}` : why); };
  if (!file) return stop(`no such file: ${config.file}`);
  const broken = program.getSyntacticDiagnostics(file)[0]; if (broken) stop(`not TypeScript: ${ts.flattenDiagnosticMessageText(broken.messageText, ' ')}`);

  const strip = (e: ts.Expression): ts.Expression => (ts.isParenthesizedExpression(e) || ts.isSatisfiesExpression(e) || ts.isAsExpression(e) || ts.isNonNullExpression(e) ? strip(e.expression) : e);
  const symbolOf = (n: ts.Node): ts.Symbol => checker.getSymbolAtLocation(n) ?? stop('this name leads nowhere', n);
  const library = (n: ts.Expression, name: string) => ts.isIdentifier(n) && n.text === name && !!symbolOf(n).declarations?.every((d) => program.isSourceFileDefaultLibrary(d.getSourceFile()));

  // Nothing that was made when the file was loaded, such as a table, may change later. When it is loaded, only `const` with values
  // that are worked out here are made. After that, code can run only in functions that other files can get: see `safe` below.
  const quiet = (n: ts.Node): void => {
    if (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n)) return;
    if (ts.isImportDeclaration(n)) { if (!n.importClause?.isTypeOnly && !Object.hasOwn(config.modules ?? {}, (n.moduleSpecifier as ts.StringLiteral).text)) stop('this file uses another one, which is outside the subset', n); return; }
    if ((ts.isBinaryExpression(n) && n.operatorToken.kind >= K.FirstAssignment && n.operatorToken.kind <= K.LastAssignment) || ts.isDeleteExpression(n)
      || ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === K.PlusPlusToken || n.operator === K.MinusMinusToken))
      || ((ts.isForOfStatement(n) || ts.isForInStatement(n)) && !ts.isVariableDeclarationList(n.initializer))) stop('something is changed here', n);
    // ways to reach what is in this file without naming it
    if (n.kind === K.ImportKeyword && ts.isCallExpression(n.parent)) stop('`import(…)` could reach this file itself', n.parent);
    if (ts.isIdentifier(n) && ['eval', 'arguments', 'require', 'module', 'exports'].includes(n.text) && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) && !(ts.isPropertyAssignment(n.parent) && n.parent.name === n)) stop(`\`${n.text}\` could change anything`, n);
    if (ts.isParameter(n) && n.name.getText() === 'this') stop('a `this` parameter is outside the subset', n);
    ts.forEachChild(n, quiet);
  };
  for (const s of file.statements) if (!(ts.isImportDeclaration(s) || ts.isTypeAliasDeclaration(s) || ts.isInterfaceDeclaration(s) || (ts.isFunctionDeclaration(s) && s.body) || (ts.isExportAssignment(s) && !s.isExportEquals && ts.isIdentifier(s.expression)) || (ts.isVariableStatement(s) && (s.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const && s.declarationList.declarations.every((d) => ts.isIdentifier(d.name))) || (ts.isExportDeclaration(s) && !s.moduleSpecifier))) stop('at the top of the file, only types, functions and `const`', s);
  quiet(file);
  if (checker.getSymbolsInScope(file, ts.SymbolFlags.Type | ts.SymbolFlags.Alias).some((s) => s.name === 'Buffer' && s.declarations?.some((d) => d.getSourceFile() === file))) stop('`Buffer` has to be the one of Node');
  const shown = new Set((checker.getSymbolAtLocation(file) ? checker.getExportsOfModule(checker.getSymbolAtLocation(file)!) : []).map((s) => (s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s)));
  // `as const` with nothing but plain values in it: a cast in there could make a part changeable again
  const plain = (e: ts.Expression): boolean => ts.isStringLiteral(e) || ts.isNumericLiteral(e) || (ts.isArrayLiteralExpression(e) && e.elements.every(plain)) || (ts.isObjectLiteralExpression(e) && e.properties.every((p) => ts.isPropertyAssignment(p) && plain(p.initializer)));
  const constant = (e: ts.Expression): boolean => (ts.isAsExpression(e) && ts.isConstTypeReference(e.type) && plain(e.expression)) || ((ts.isSatisfiesExpression(e) || ts.isParenthesizedExpression(e)) && constant(e.expression));
  // `lasting`: the objects and lists that were made when the file was loaded, so that every call has the same ones
  const NONE: Env = new Map(), tops = new Map<ts.Symbol, V>(), busy: ts.Node[] = [], lasting = new Set<V>();
  let lines: string[] = [], fresh = 0, depth = 0;
  const emit = (what: string) => { const v = `v${small(++fresh)}`; lines.push(`let ${v} ← ${what}`); return v; };
  const silent = <T>(n: ts.Node, f: () => T): T => { const before = lines.length, r = f(); if (lines.length !== before) stop('something is read here that may not be read each time', n); return r; };
  const whole = (v: V, n: ts.Node): number => ('num' in v && Number.isSafeInteger(v.num) && v.num >= 0 ? v.num : stop('this has to be a whole number that is known', n));
  const text = (v: V, n: ts.Node): string => ('str' in v ? v.str : stop('this has to be a text that is known', n));
  // the order of `Object.entries` is the order in which they are written, but not for names that are numbers
  const key = (name: string, n: ts.Node): string => (/^[A-Za-z_$][\w$]*$/.test(name) && name !== '__proto__' ? name : stop('this name of a field is outside the subset', n));

  function top(s: ts.Symbol, n: ts.Node): V {
    const d = s.declarations?.length === 1 ? s.declarations[0] : stop('this name is outside the subset', n);
    if (ts.isFunctionDeclaration(d) && ts.isSourceFile(d.parent)) return { fn: d, env: NONE };
    if (!(ts.isVariableDeclaration(d) && ts.isVariableDeclarationList(d.parent) && ts.isSourceFile(d.parent.parent.parent) && d.initializer)) return stop('this name is outside the subset', n);
    if (busy.length && d.pos >= busy.at(-1)!.pos) return stop('this is used before it has a value', n);
    const had = tops.get(s); if (had) return had;
    busy.push(d); const v = silent(d, () => value(d.initializer!, new Map())); busy.pop();
    if (('obj' in v || 'list' in v || 'kept' in v) && shown.has(s) && !constant(d.initializer)) stop('other files could change this: it needs `as const`, and only plain values in it', d);
    tops.set(s, v); return v;
  }
  function call(f: V, args: V[], n: ts.Node): V {
    if (!('fn' in f)) return stop('this isn\'t a function that is known', n); const { fn } = f, env: Env = new Map(f.env);
    if (fn.asteriskToken || fn.modifiers?.some((m) => m.kind === K.AsyncKeyword) || !fn.body) return stop('this kind of function is outside the subset', fn);
    if (++depth > 40) stop('functions that call each other this deep are outside the subset', n);
    fn.parameters.forEach((p, i) => { if (p.dotDotDotToken) stop('this parameter is outside the subset', p); const a = args[i]; bind(p.name, p.initializer && (!a || 'nothing' in a) ? value(p.initializer, env) : a ?? stop('every argument has to be given', n), env); });
    const r = ts.isBlock(fn.body) ? run(fn.body.statements, env) ?? { nothing: true as const } : value(fn.body, env); depth--; return r;
  }
  function bind(name: ts.BindingName, v: V, env: Env): void {
    if (ts.isIdentifier(name)) { env.set(symbolOf(name), v); return; }
    if (!ts.isArrayBindingPattern(name) || !('list' in v)) return stop('this pattern is outside the subset', name);
    name.elements.forEach((e, i) => { if (ts.isOmittedExpression(e)) return; if (e.initializer || e.dotDotDotToken) stop('this pattern is outside the subset', e); bind(e.name, v.list[i] ?? stop('there is no such element', e), env); });
  }
  // `throw new Error(…)`, with nothing in it that others could keep: they can catch what is thrown
  const throws = (s: ts.Statement, env: Env): boolean => {
    if (ts.isBlock(s)) return s.statements.length === 1 && throws(s.statements[0], env); if (!ts.isThrowStatement(s)) return false;
    const e = s.expression, says = (x: ts.Expression) => { const v = silent(x, () => value(x, env)); return simple(v) || 'is' in v; };
    if (!ts.isNewExpression(e) || !library(e.expression, 'Error') || (e.arguments ?? []).length > 1) return stop('only `throw new Error(…)`', s);
    return (e.arguments ?? []).every((a) => (ts.isTemplateExpression(a) ? a.templateSpans.every((t) => says(t.expression)) : says(a))) || stop('an error can only say a text here', s);
  };
  /** What the statements give back, or `undefined` if they end without a `return`. */
  function run(list: readonly ts.Statement[], env: Env): V | undefined {
    for (const s of list) {
      if (ts.isReturnStatement(s)) return s.expression ? value(s.expression, env) : { nothing: true };
      if (ts.isVariableStatement(s)) { for (const d of s.declarationList.declarations) bind(d.name, value(d.initializer ?? stop('only `const` with a value', d), env), env); continue; }
      if (ts.isExpressionStatement(s) && ts.isCallExpression(s.expression)) { value(s.expression, env); continue; }
      if (ts.isIfStatement(s)) {
        const c = value(s.expression, env);
        if ('bool' in c) { const taken = c.bool ? s.thenStatement : s.elseStatement, r = taken && run([taken], env); if (r) return r; continue; }
        if (!('is' in c && c.is === 'test') || !throws(s.thenStatement, env) || s.elseStatement) return stop('an `if` about the bytes has to throw, and have no `else`', s);
        lines.push(`Bytes.stopIf ${c.s}`); continue;
      }
      if (ts.isBlock(s)) { const r = run(s.statements, env); if (r) return r; continue; }
      if (ts.isSwitchStatement(s)) {
        const on = text(value(s.expression, env), s.expression); let found: ts.CaseClause | undefined;
        for (const c of s.caseBlock.clauses) { if (!ts.isCaseClause(c)) return stop('a `default` is outside the subset', c); if (!c.statements.length || !ts.isReturnStatement(c.statements.at(-1)!)) return stop('a case has to end in a `return`', c); if (!ts.isStringLiteral(c.expression)) return stop('a case has to be a text', c); if (c.expression.text === on) found ??= c; }
        return run((found ?? stop(`there is no case for ${JSON.stringify(on)}`, s)).statements, env);
      }
      return stop(`${K[s.kind]} is outside the subset`, s);
    }
    return undefined;
  }

  function value(node: ts.Expression, env: Env): V { const v = worth(node, env); if (busy.length) keep(v); return v; }
  const keep = (v: V): void => { if (lasting.has(v)) return; lasting.add(v); inner(v).forEach(keep); };
  const simple = (v: V) => 'num' in v || 'str' in v || 'bool' in v || 'plain' in v || 'nothing' in v, inner = (v: V): V[] => ('obj' in v ? [...v.obj.values()] : 'list' in v ? v.list : 'kept' in v ? v.kept.map((x) => x.of) : []);
  function worth(node: ts.Expression, env: Env): V {
    const e = strip(node);
    if (ts.isStringLiteral(e)) return { str: e.text };
    if (ts.isNumericLiteral(e)) return Number.isSafeInteger(Number(e.text)) ? { num: Number(e.text) } : stop('only whole numbers', e);
    if (ts.isBigIntLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return { plain: true };
    if (e.kind === K.TrueKeyword || e.kind === K.FalseKeyword) return { bool: e.kind === K.TrueKeyword };
    if (ts.isIdentifier(e)) { const s = symbolOf(e); return env.get(s) ?? top(s, e); }
    if (ts.isArrowFunction(e)) return { fn: e, env };
    if (ts.isArrayLiteralExpression(e)) return { list: e.elements.map((x) => (ts.isSpreadElement(x) || ts.isOmittedExpression(x) ? stop('this list is outside the subset', x) : value(x, env))) };
    if (ts.isObjectLiteralExpression(e)) {
      const obj = new Map<string, V>(), own = new Set<string>(), put = (name: string, v: V, n: ts.Node) => { if (own.has(name)) stop('a field is there twice', n); own.add(name); obj.set(key(name, n), v); };
      for (const p of e.properties) {
        if (ts.isSpreadAssignment(p)) { const o = value(p.expression, env); if (!('obj' in o)) return stop('this is outside the subset', p); for (const [name, v] of o.obj) obj.set(name, v); }
        else if (ts.isShorthandPropertyAssignment(p)) { const s = checker.getShorthandAssignmentValueSymbol(p) ?? stop('this name leads nowhere', p); put(p.name.text, env.get(s) ?? top(s, p), p); }
        else if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name))) put(p.name.text, value(p.initializer, env), p);
        else return stop('this object is outside the subset', p);
      }
      return { obj };
    }
    if (ts.isPropertyAccessExpression(e) && !e.questionDotToken) {
      const o = value(e.expression, env), name = e.name.text;
      if ('obj' in o) return o.obj.get(name) ?? stop('there is no such field', e);
      if (name === 'length' && 'list' in o) return { num: o.list.length }; if (name === 'length' && 'is' in o && o.is === 'bytes') return { is: 'size', s: `${o.s}.size` };
      return stop('this is outside the subset', e);
    }
    if (ts.isElementAccessExpression(e) && !e.questionDotToken) {
      const o = value(e.expression, env), i = value(e.argumentExpression, env);
      return ('obj' in o ? o.obj.get(text(i, e)) : 'list' in o ? o.list[whole(i, e)] : undefined) ?? stop('there is no such element', e);
    }
    if (ts.isPrefixUnaryExpression(e) && e.operator === K.MinusToken) { const a = value(e.operand, env); return 'num' in a ? { num: -a.num } : 'plain' in a ? a : stop('this is outside the subset', e); }
    if (ts.isPrefixUnaryExpression(e) && e.operator === K.ExclamationToken) { const a = value(e.operand, env); return 'bool' in a ? { bool: !a.bool } : 'is' in a && a.is === 'test' ? { is: 'test', s: `(¬ ${a.s})` } : stop('this has to be true or false', e.operand); }
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind, a = value(e.left, env);
      if (op === K.AmpersandAmpersandToken || op === K.BarBarToken) {
        const and = op === K.AmpersandAmpersandToken; if ('bool' in a) return a.bool === and ? value(e.right, env) : a;
        const b = silent(e.right, () => value(e.right, env)); return 'is' in a && a.is === 'test' && 'is' in b && b.is === 'test' ? { is: 'test', s: `(${a.s} ${and ? '∧' : '∨'} ${b.s})` } : stop('both sides have to be tests', e);
      }
      const b = value(e.right, env);
      if ('num' in a && 'num' in b) {
        const r = op === K.PlusToken ? a.num + b.num : op === K.MinusToken ? a.num - b.num : op === K.AsteriskToken ? a.num * b.num : undefined; if (r !== undefined) return Number.isSafeInteger(r) ? { num: r } : stop('this number is too large', e);
        const t = ({ [K.LessThanToken]: a.num < b.num, [K.LessThanEqualsToken]: a.num <= b.num, [K.GreaterThanToken]: a.num > b.num, [K.GreaterThanEqualsToken]: a.num >= b.num, [K.EqualsEqualsEqualsToken]: a.num === b.num, [K.ExclamationEqualsEqualsToken]: a.num !== b.num } as Record<number, boolean>)[op]; return t === undefined ? stop('this is outside the subset', e) : { bool: t };
      }
      const sign = op === K.EqualsEqualsEqualsToken ? '=' : op === K.ExclamationEqualsEqualsToken ? '≠' : undefined; if (!sign || !('is' in a)) return stop('this is outside the subset', e);
      if (a.is === 'size') return { is: 'test', s: `(${a.s} ${sign} ${whole(b, e.right)})` };
      if (a.is === 'UInt8' || a.is === 'UInt16' || a.is === 'UInt32') return { is: 'test', s: `(${a.s}.toNat ${sign} ${whole(b, e.right)})` }; // a UInt64 is a bigint, which never equals a number
      if (a.is === 'text') { const t = text(b, e.right); return /^[ !#-[\]-~]*$/.test(t) ? { is: 'test', s: `(${a.s} ${sign} "${t}")` } : stop('this text is outside the subset', e.right); }
      return stop('this is outside the subset', e);
    }
    if (ts.isNewExpression(e)) {
      const s = symbolOf(e.expression), from = s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s, given = e.arguments ?? [];
      if (from.name !== config.made.class || from.declarations?.some((d) => d.getSourceFile() === file || program.isSourceFileDefaultLibrary(d.getSourceFile())) || given.length !== 1) return stop('this is outside the subset', e);
      const b = value(given[0], env); return 'is' in b && b.is === 'bytes' ? { is: 'made', s: emit(`make ${b.s}`) } : stop('this has to be made from bytes', e);
    }
    if (ts.isCallExpression(e) && !e.questionDotToken) {
      if (e.arguments.some(ts.isSpreadElement) && !(ts.isPropertyAccessExpression(e.expression) && library(e.expression.expression, 'Math'))) return stop('spread arguments are outside the subset', e);
      if (ts.isIdentifier(e.expression) || ts.isCallExpression(e.expression)) { const f = value(e.expression, env); return call(f, e.arguments.map((a) => value(a, env)), e); }
      if (!ts.isPropertyAccessExpression(e.expression) || e.expression.questionDotToken) return stop('this call is outside the subset', e);
      const on = e.expression.expression, name = e.expression.name.text, count = (n: number) => { if (e.arguments.length !== n) stop('this is outside the subset', e); };
      const each = (list: V[], f: V) => list.map((x, i) => { if ('fn' in f && f.fn.parameters.length > 2) stop('a function that looks at the list is outside the subset', e); return call(f, [x, { num: i }], e); });
      if (library(on, 'Object')) {
        count(1); const o = value(e.arguments[0], env);
        if (name === 'entries' && 'obj' in o) return { list: [...o.obj].map(([n, v]) => ({ list: [{ str: n }, v] })) }; if (name === 'values' && 'obj' in o) return { list: [...o.obj.values()] };
        if (name === 'fromEntries' && 'list' in o) return { obj: new Map(o.list.map((p): [string, V] => ('list' in p && p.list.length === 2 ? [key(text(p.list[0], e), e), p.list[1]] : stop('this is outside the subset', e)))) };
      }
      if (library(on, 'Math') && name === 'max') { const l = e.arguments.flatMap((a) => { if (!ts.isSpreadElement(a)) return [value(a, env)]; const v = value(a.expression, env); return 'list' in v ? v.list : stop('this is outside the subset', a); }).map((v) => whole(v, e)); return l.length ? { num: Math.max(...l) } : stop('the largest of nothing', e); }
      if (library(on, 'Array') && name === 'from') { count(2); const o = value(e.arguments[0], env), n = 'obj' in o && o.obj.size === 1 && o.obj.get('length'); const size = n ? whole(n, e) : stop('this is outside the subset', e), f = value(e.arguments[1], env); if (size > 256 || !('fn' in f) || f.fn.parameters.length > 2) return stop('this is outside the subset', e);
        return { list: Array.from({ length: size }, (_, i) => call(f, [{ nothing: true }, { num: i }], e)) }; }
      const o = value(on, env), args = e.arguments.map((a) => value(a, env));
      if ('list' in o && name === 'map') { count(1); return { list: each(o.list, args[0]) }; }
      if ('list' in o && name === 'filter') {
        count(1); const tests = silent(e, () => each(o.list, args[0]));
        if (tests.every((t) => 'bool' in t)) return { list: o.list.filter((_, i) => (tests[i] as { bool: boolean }).bool) };
        return { kept: tests.map((t, i) => ('is' in t && t.is === 'test' ? { test: t.s, of: o.list[i] } : stop('this function has to give back a test', e))) };
      }
      if ('is' in o && o.is === 'bytes') {
        if (Object.hasOwn(READS, name)) { count(1); return { is: READS[name][0], s: emit(`Bytes.${READS[name][1]} ${o.s} ${whole(args[0], e)}`) }; }
        if (name === 'subarray') { count(2); const [a, b] = args.map((x) => whole(x, e)); return { is: 'bytes', s: `(${o.s}.extract ${a} ${b})` }; }
        if (name === 'toString') { count(3); const [a, b] = args.slice(1).map((x) => whole(x, e)); return text(args[0], e) === 'latin1' ? { is: 'text', s: `Bytes.latin1 ${o.s} ${a} ${b}` } : stop('only latin1 is in the subset', e); }
      }
    }
    return stop('this is outside the subset', e);
  }

  // Another file can call what this one exports, with anything. So such a function either takes one Buffer, and is worked out here
  // to give back only what it made itself, or it uses what was made at the start only to read something that isn't an object.
  const leaks = (v: V): boolean => 'fn' in v || (!simple(v) && !('is' in v) && lasting.has(v)) || inner(v).some(leaks);
  const onlyReads = (n: ts.Node, v: V): boolean => { // from the name `n`, whose value is `v`, down to something simple
    if (simple(v)) return true; let p = n.parent; if (ts.isParenthesizedExpression(p) || ts.isNonNullExpression(p)) return onlyReads(p, v);
    if (ts.isPropertyAccessExpression(p) && p.expression === n) { const x = 'obj' in v ? v.obj.get(p.name.text) : undefined; return 'list' in v && p.name.text === 'length' ? true : !!x && onlyReads(p, x); }
    if (!ts.isElementAccessExpression(p) || p.expression !== n) return false; const a = p.argumentExpression, x = ts.isStringLiteral(a) && 'obj' in v ? v.obj.get(a.text) : ts.isNumericLiteral(a) && 'list' in v ? v.list[Number(a.text)] : undefined; if (x) return onlyReads(p, x);
    let up: ts.Node = p; while (ts.isParenthesizedExpression(up.parent) || ts.isNonNullExpression(up.parent) || ts.isAsExpression(up.parent) || ts.isSatisfiesExpression(up.parent)) up = up.parent; const q = up.parent;
    return inner(v).every(simple) && ts.isBinaryExpression(q) && COUNTS.has(q.operatorToken.kind); // a key that isn't known can also be `constructor` or `push`: so only to count with or to compare
  };
  const fine = new Map<Fn, Set<Env>>();
  const safe = (f: { fn: Fn; env: Env }): void => {
    if (fine.get(f.fn)?.has(f.env)) return; fine.set(f.fn, (fine.get(f.fn) ?? new Set()).add(f.env)); const { parameters: ps } = f.fn, deep = depth;
    if (ps.length === 1 && !ps[0].dotDotDotToken && !ps[0].initializer && ps[0].type?.getText() === 'Buffer') try { lines = []; if (!leaks(call(f, [{ is: 'bytes', s: 'data' }], f.fn))) return; } catch (e) { if (!(e instanceof Refused)) throw e; } finally { depth = deep; }
    const look = (n: ts.Node): void => {
      if (ts.isTypeNode(n) && !ts.isExpressionWithTypeArguments(n)) return;
      if (ts.isIdentifier(n)) {
        const p = n.parent, s = ts.isShorthandPropertyAssignment(p) ? checker.getShorthandAssignmentValueSymbol(p) : checker.getSymbolAtLocation(n), d = s?.declarations?.[0];
        if (!s || !d || d.getSourceFile() !== file || s.flags & ts.SymbolFlags.Alias || !(s.flags & ts.SymbolFlags.Variable || s.flags & ts.SymbolFlags.Function)) return; // a field, a type, or from elsewhere
        for (let x: ts.Node = d; x; x = x.parent) if (x === f.fn && d !== f.fn) return; // its own
        const v = f.env.get(s) ?? top(s, n); if ('fn' in v) safe(v); else if (!onlyReads(n, v)) stop('other files could get this here, and change it', n); return;
      }
      ts.forEachChild(n, look);
    };
    ts.forEachChild(f.fn, look);
  };
  for (const st of file.statements) if (ts.isVariableStatement(st)) for (const d of st.declarationList.declarations) top(symbolOf(d.name), d); // all of them, as Node does when it loads the file

  const words = new Set([...WORDS, 'Bytes', 'make', config.namespace]);
  const defs = Object.entries(config.functions).map(([name, { gives, lists = {} }]) => {
    const s = checker.getSymbolsInScope(file, ts.SymbolFlags.Value).find((x) => x.name === name && x.declarations?.[0]?.getSourceFile() === file) ?? stop(`no ${name} in ${config.file}`), f = top(s, file);
    if (exportedElse(file, checker, name, s)) stop(`other files get something else as ${name}`, s.declarations![0]); if (words.has(name)) stop(`${name} is a word of Lean`); if (!('fn' in f) || f.fn.parameters.length !== 1 || !ts.isIdentifier(f.fn.parameters[0].name) || f.fn.parameters[0].type?.getText() !== 'Buffer') return stop(`${name} has to be a function of one Buffer`, s.declarations![0]);
    lines = []; fresh = 0;
    const show = (v: V, as: string | undefined, n = s.declarations![0] as ts.Node): string => {
      if (lasting.has(v) && ('obj' in v || 'list' in v)) return stop('this gives back an object that isn\'t made anew by each call', n);
      if ('num' in v) return `(${whole(v, n)} : Nat)`; if ('is' in v && !['bytes', 'size', 'text', 'test'].includes(v.is)) return v.s;
      if ('obj' in v && as) return `({ ${[...v.obj].map(([k, x]) => { if (words.has(k)) stop(`${k} is a word of Lean`, n); return `${k} := ${'kept' in x || 'list' in x ? list(x, lists[k] ?? stop(`what is in the list ${k}?`, n)) : show(x, undefined)}`; }).join(', ')} } : ${as})`;
      return stop('this can\'t be written out', n);
    };
    const list = (v: V, as: string): string => (lasting.has(v) ? stop('this gives back a list that isn\'t made anew by each call', s.declarations![0]) : 'kept' in v ? `(Bytes.kept [\n${v.kept.map((x) => `    (decide ${x.test}, ${show(x.of, as)})`).join(',\n')}])` : 'list' in v ? `[${v.list.map((x) => show(x, as)).join(', ')}]` : stop('this can\'t be written out'));
    const r = show(call(f, [{ is: 'bytes', s: 'data' }], file), gives);
    return `/-- ${where(s.declarations![0])} -/\ndef ${name} (make : ByteArray → Option ${config.made.lean}) (data : ByteArray) : Option ${gives} := do\n${lines.map((l) => `  ${l}\n`).join('')}  some ${r}`;
  });
  for (const s of shown) if (s.flags & (ts.SymbolFlags.Variable | ts.SymbolFlags.Function) && s.declarations?.[0]?.getSourceFile() === file) { const v = top(s, s.declarations[0]); if ('fn' in v) safe(v); }
  const own = Object.keys(config.functions).filter((f) => ![...shown].some((s) => s.name === f || s.declarations?.[0] === checker.getSymbolsInScope(file, ts.SymbolFlags.Value).find((x) => x.name === f)?.declarations?.[0]));
  const lean = `/-\nMade by awaitproof from ${config.file}, ${config.from}. Don't change it by hand.\n-/\n${['Awaitproof.Bytes', ...config.imports].map((i) => `import ${i}`).join('\n')}\nset_option autoImplicit false\nset_option linter.unusedVariables false\nnamespace ${config.namespace}\nopen Awaitproof\n\n${defs.join('\n\n')}\n\nend ${config.namespace}\n`;
  return { lean, report: [`read from ${config.file}: ${Object.keys(config.functions).join(', ')}`, ...(own.length ? [`not exported, so only this file can use it: ${own.join(', ')}`] : [])] };
}

if (process.argv[1] && import.meta.filename === path.resolve(process.argv[1])) {
  const configPath = path.resolve(process.argv[2]);
  try {
    const { lean, report } = records(configPath), out = path.resolve(path.dirname(configPath), (JSON.parse(fs.readFileSync(configPath, 'utf8')) as Config).out);
    fs.writeFileSync(out, lean); console.log(report.join('\n'));
  } catch (e) { fs.rmSync(path.resolve(path.dirname(configPath), JSON.parse(fs.readFileSync(configPath, 'utf8')).out), { force: true }); if (!(e instanceof Refused)) throw e; console.error('REFUSED ' + e.message); process.exit(1); }
}
