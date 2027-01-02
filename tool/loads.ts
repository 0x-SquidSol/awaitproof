// `import('./shop.js')` says which file it loads. `import(p)` doesn't, and neither does `createRequire(import.meta.url)('./shop.js')`. This works out the text as far as it goes:
//   const p = '../src/shop.js'; import(p)         a name that is set once
//   import(new URL('../src/shop.js', import.meta.url)), import(path.join(import.meta.dirname, '../src/shop.js')), import(`${dir}/shop.js`)
//   import(`./texts/${lang}.js`)                  only the beginning is known: it can be each file in `texts`
// What isn't known stands for a name in the folder before it. If that comes from outside and nothing follows it, such as `path.join(dir, process.argv[2])`, it can be any file.
import path from 'node:path';
import ts from 'typescript';

/** `text`: what is known, with `/` between folders. `whole`: is that all of it? If not, only the beginning. `ends`: and does something known come after what isn't? */
type Text = { text: string; whole: boolean; ends?: boolean };
/** `from`, `to`: what loads it, in the text of the file. For `import(p)` that is only `p`, for `load(p)` all of it, and for `files.map(require)` only `require`, which can load any file then. */
export type Load = Text & { from: number; to: number; kind: 'import' | 'call' | 'given' };

const MAYBE = /\b(import|require|createRequire|createJiti|jiti|tsImport|importActual|requireActual)\b(?!\s*(\{|\*|type\b|['"]))/, LOADS = /^(require|tsImport|importActual|requireActual)$/, MAKES = /(^|\.)(createRequire|createJiti|jiti)$/;
const TEMP = '/<temp>'; // where `os.tmpdir()` is: outside of the project
const SAME = /^(fileURLToPath|pathToFileURL|realpath|realpathSync|String|decodeURIComponent|decodeURI|normalize)$/, ANY: Text = { text: '', whole: false };

/** A quick look: could there be one in this text? */
export const isUnclear = (text: string): boolean => MAYBE.test(text);
/** All in this file that don't say it with a plain text, in the order of the text. */
export function loadsOf(f: ts.SourceFile, name: string, root: string): Load[] {
  const loads: Load[] = []; if (!isUnclear(f.text)) return loads; const isJs = /\.[cm]?jsx?$/.test(name);
  const walk = (n: ts.Node, on: (n: ts.Node, p?: ts.Node) => void, p?: ts.Node): void => { on(n, p); ts.forEachChild(n, (c) => walk(c, on, n)); }, strip = (e: ts.Node): ts.Node => (ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isNonNullExpression(e) || ts.isSatisfiesExpression(e) ? strip(e.expression) : e);
  // What each name is set to, in the part of the file where it has that meaning. `e`: only if it is set once. `own`: a function of this project, so what it does isn't known by its name
  type Said = { from: number; to: number; e?: ts.Expression; own?: boolean }; const names = new Map<string, Said[]>(), again = new Set<string>(), isFunction = (e?: ts.Node) => !!e && ts.isFunctionLike(strip(e));
  const put = (n: ts.Node | undefined, at: ts.Node, e?: ts.Expression, own = isFunction(e)): void => { if (!n) return; if (ts.isIdentifier(n)) names.set(n.text, [...(names.get(n.text) ?? []), { from: at.pos, to: at.end, ...(e && { e }), own }]); else if (ts.isObjectBindingPattern(n) || ts.isArrayBindingPattern(n)) for (const x of n.elements) if (ts.isBindingElement(x)) put(x.name, at); };
  const setAgain = (n: ts.Node): void => { if (ts.isIdentifier(n)) again.add(n.text); else if (!ts.isPropertyAccessExpression(n) && !ts.isElementAccessExpression(n)) ts.forEachChild(n, setAgain); };
  const look = (n: ts.Node, block: ts.Node, body: ts.Node): void => {
    if (ts.isVariableDeclarationList(n)) for (const d of n.declarations) put(d.name, n.flags & ts.NodeFlags.BlockScoped ? block : body, d.initializer); if (ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n) || ts.isEnumDeclaration(n)) put(n.name, block, undefined, true);
    if (ts.isImportDeclaration(n) && /^(\.|#|~|@\/)/.test((n.moduleSpecifier as ts.StringLiteral).text)) { const c = n.importClause, b = c?.namedBindings; for (const x of [c?.name, ...(b ? (ts.isNamespaceImport(b) ? [b.name] : b.elements.map((q) => q.name)) : [])]) put(x, f, undefined, true); }
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) setAgain(n.left); if ((ts.isForOfStatement(n) || ts.isForInStatement(n)) && !ts.isVariableDeclarationList(n.initializer)) setAgain(n.initializer); if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && ts.isIdentifier(n.operand)) again.add(n.operand.text);
    const isBody = ts.isFunctionLike(n); if (isBody) { for (const x of n.parameters) put(x.name, n); if (ts.isFunctionExpression(n)) put(n.name, n, undefined, true); } if (ts.isCatchClause(n)) put(n.variableDeclaration?.name, n);
    const inner = isBody || ts.isBlock(n) || ts.isForStatement(n) || ts.isForOfStatement(n) || ts.isForInStatement(n) || ts.isCaseBlock(n) || ts.isModuleBlock(n) ? n : block; ts.forEachChild(n, (c) => look(c, inner, isBody || ts.isModuleBlock(n) ? n : body));
  }; look(f, f, f);
  // The nearest one around it. Two in the same place, or one that is set again, can be anything
  const said = (n: ts.Identifier): Said | undefined => { const l = (names.get(n.text) ?? []).filter((x) => x.from <= n.pos && n.end <= x.to), size = Math.min(...l.map((x) => x.to - x.from)), near = l.filter((x) => x.to - x.from === size); return near.length > 1 || (near.length && again.has(n.text)) ? { from: 0, to: 0, own: near.some((x) => x.own) } : near[0]; };
  const called = (e: ts.Node): string => { const x = strip(e), on = ts.isPropertyAccessExpression(x) ? strip(x.expression) : x; if (ts.isIdentifier(on) && said(on)?.own) return ''; return ts.isIdentifier(x) ? x.text : ts.isPropertyAccessExpression(x) ? x.name.text : ''; }, isMeta = (e: ts.Node) => ts.isMetaProperty(strip(e));
  const comesFromOutside = (e: ts.Node, depth = 0): boolean => { let yes = false; walk(e, (n, p) => { if (ts.isIdentifier(n) && !(p && ts.isPropertyAccessExpression(p) && p.name === n)) { const to = said(n)?.e; yes ||= (n.text === 'process' && !(p && ts.isPropertyAccessExpression(p) && p.name.text === 'cwd')) || (!!to && depth < 9 && comesFromOutside(to, depth + 1)); } }); return yes; };
  const textOf = (e: ts.Node | undefined, depth = 0): Text => {
    const x = e && strip(e), go = (y: ts.Node | undefined) => textOf(y, depth + 1); if (!x || depth > 20) return ANY; if (ts.isStringLiteralLike(x)) return { text: x.text.replace(/\\/g, '/'), whole: true };
    if (ts.isIdentifier(x)) { const to = said(x); return to ? go(to.e) : x.text === '__dirname' ? { text: path.posix.dirname(name), whole: true } : x.text === '__filename' ? { text: name, whole: true } : ANY; } if (ts.isAwaitExpression(x)) return go(x.expression);
    if (ts.isTemplateExpression(x)) return join([{ text: x.head.text, whole: true }, ...x.templateSpans.flatMap((s) => [go(s.expression), { text: s.literal.text, whole: true }])], ''); if (ts.isBinaryExpression(x) && x.operatorToken.kind === ts.SyntaxKind.PlusToken) return join([go(x.left), go(x.right)], '');
    if (ts.isPropertyAccessExpression(x)) { const k = x.name.text; if (isMeta(x.expression)) return k === 'dirname' ? { text: path.posix.dirname(name), whole: true } : k === 'filename' || k === 'url' ? { text: name, whole: true } : ANY; return k === 'href' || k === 'pathname' ? go(x.expression) : ANY; }
    if (ts.isNewExpression(x) && called(x.expression) === 'URL') { const a = go(x.arguments?.[0]), b = x.arguments?.[1] ? go(x.arguments[1]) : undefined; if (!b) return a; return b.whole && path.isAbsolute(b.text) && !/^(\/|[a-z]+:)/i.test(a.text) ? join([{ text: b.text.endsWith('/') ? b.text.slice(0, -1) : path.posix.dirname(b.text), whole: true }, a], '/') : ANY; }
    if (!ts.isCallExpression(x)) return ANY; const k = called(x.expression), on = ts.isPropertyAccessExpression(strip(x.expression)) ? (strip(x.expression) as ts.PropertyAccessExpression).expression : undefined, a = x.arguments;
    if (k === 'toString' && on) return go(on); if (k === 'cwd') return { text: root, whole: true }; if (k === 'tmpdir') return { text: TEMP, whole: true }; if (/^mkdtemp(Sync)?$/.test(k)) return { text: go(a[0]).text, whole: false }; if (SAME.test(k) || (k === 'resolve' && on && (isMeta(on) || called(on) === 'require'))) return go(a[0]); if (k === 'dirname') { const d = go(a[0]); return d.whole ? { text: path.posix.dirname(d.text), whole: true } : ANY; }
    if (k === 'join' || k === 'resolve') { if (a.some(ts.isSpreadElement)) return ANY; let l = a.map(go); if (k === 'resolve') { const i = l.findLastIndex((t) => path.isAbsolute(t.text)); l = i < 0 ? [{ text: root, whole: true }, ...l] : l.slice(i); } return join(l, '/'); } return ANY;
  };
  // The parts one after the other, up to the first that isn't known. What stands behind that can't lead out of the folder, or nothing is known
  const join = (l: Text[], between: string): Text => { l = l.filter((t) => t.text || !t.whole); const i = l.findIndex((t) => !t.whole); if (i < 0) return { text: l.map((t) => t.text).join(between), whole: true }; return l.slice(i + 1).some((t) => /(^|\/)\.\.(\/|$)/.test(t.text)) ? ANY : { text: [...l.slice(0, i).map((t) => t.text), l[i].text].join(between), whole: false, ends: i < l.length - 1 || !!l[i].ends }; };
  const isLoader = (e: ts.Node, depth = 0): boolean => {
    const x = strip(e); if (depth > 9) return false; if (ts.isIdentifier(x)) { const to = said(x)?.e; return to ? isLoader(to, depth + 1) : LOADS.test(x.text); } if (ts.isCallExpression(x)) return MAKES.test(x.expression.getText(f)) || (called(x.expression) === 'bind' && isLoader((strip(x.expression) as ts.PropertyAccessExpression).expression, depth + 1));
    return ts.isPropertyAccessExpression(x) && (LOADS.test(x.name.text) || (x.name.text === 'import' && isLoader(x.expression, depth + 1)));
  };
  walk(f, (n, p) => {
    if (ts.isIdentifier(n) && p && ts.isCallExpression(p) && p.arguments.includes(n) && isLoader(n)) loads.push({ ...ANY, from: n.getStart(f), to: n.end, kind: 'given' }); if (!ts.isCallExpression(n)) return; const isImport = n.expression.kind === ts.SyntaxKind.ImportKeyword; if (!isImport && !isLoader(n.expression)) return;
    const a = n.arguments[0], e = strip(n.expression), isKnown = !!a && ts.isStringLiteralLike(a) && (isImport || (isJs && ts.isIdentifier(e) && e.text === 'require' && !names.has('require'))); if (!a || isKnown) return; // TypeScript knows those
    const t = ts.isSpreadElement(a) ? ANY : textOf(a), known = !t.whole && !t.ends && comesFromOutside(a) ? ANY : t, [from, to] = isImport ? [a.getStart(f), a.end] : [n.getStart(f), n.end]; loads.push({ ...known, from, to, kind: isImport ? 'import' : 'call' });
  });
  return loads.sort((a, b) => a.from - b.from);
}
