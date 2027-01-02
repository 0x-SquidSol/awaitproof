// What the program puts where each file can reach it: `globalThis.shop = shop`, and then another file says `shop.refund(order)` without an import.
import ts from 'typescript';

const WORD = /\b(globalThis|global|window|self)\b/, IS = /^(globalThis|global|window|self)$/, DEFINES = /^(assign|defineProperty|defineProperties|set)$/;
/** `names`: what is put there. `any`: also under a name that isn't known, as in `globalThis[name] = shop`. */
export type Globals = { names: Set<string>; any: boolean };

/** Adds to `to` what this file of the program puts there. */
export function globalsOf(f: ts.SourceFile, to: Globals): void {
  const walk = (n: ts.Node, on: (n: ts.Node) => void): void => { on(n); ts.forEachChild(n, (c) => walk(c, on)); }, name = (n: ts.Node | undefined): void => { if (n && (ts.isIdentifier(n) || ts.isStringLiteralLike(n))) to.names.add(n.text); else if (!n || !ts.isNumericLiteral(n)) to.any = true; };
  const isWrap = (n: ts.Node): n is ts.ParenthesizedExpression => ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n) || ts.isSatisfiesExpression(n) || ts.isTypeAssertionExpression(n), up = (n: ts.Node): ts.Node => (isWrap(n.parent) ? up(n.parent) : n), strip = (n: ts.Node): ts.Node => (isWrap(n) ? strip(n.expression) : n);
  const declared = (n: ts.Node): void => { if (ts.isIdentifier(n)) name(n); else walk(n, (x) => { if (ts.isBindingElement(x) && ts.isIdentifier(x.name)) name(x.name); }); };
  if (!ts.isExternalModule(f)) for (const s of f.statements) { if (ts.isVariableStatement(s)) s.declarationList.declarations.forEach((d) => declared(d.name)); else if ((ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s)) && s.name) name(s.name); } // without an import or an export, all that stands at the top can be used by another file
  if (!WORD.test(f.text)) return; f = ts.createSourceFile(f.fileName, f.text, ts.ScriptTarget.Latest, true); // with a parent for each node
  const isOneOf = (n: ts.Node): n is ts.BinaryExpression | ts.ConditionalExpression => ts.isConditionalExpression(n) || (ts.isBinaryExpression(n) && [ts.SyntaxKind.BarBarToken, ts.SyntaxKind.QuestionQuestionToken, ts.SyntaxKind.AmpersandAmpersandToken].includes(n.operatorToken.kind)), isSet = (n: ts.Node): n is ts.BinaryExpression => ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment;
  // Is it that object? `also`: other names for it, as in `const g = globalThis as any`
  const own = new Set<string>(), also = new Set<string>(), isSame = (e: ts.Node): boolean => { const x = strip(e); return ts.isIdentifier(x) ? IS.test(x.text) || also.has(x.text) : ts.isPropertyAccessExpression(x) ? IS.test(x.name.text) && isSame(x.expression) : ts.isConditionalExpression(x) ? isSame(x.whenTrue) || isSame(x.whenFalse) : ts.isBinaryExpression(x) && (isOneOf(x) || isSet(x)) && (isSame(x.left) || isSame(x.right)); };
  for (let size = -1; size !== also.size;) { size = also.size; walk(f, (n) => { if (isSet(n)) { const to = strip(n.left); if (ts.isIdentifier(to) && isSame(n.right)) also.add(to.text); } else if ((ts.isVariableDeclaration(n) || ts.isParameter(n) || ts.isBindingElement(n)) && ts.isIdentifier(n.name) && n.initializer && isSame(n.initializer)) also.add(n.name.text); }); }
  walk(f, (n) => { if ((ts.isVariableDeclaration(n) || ts.isParameter(n) || ts.isBindingElement(n)) && ts.isIdentifier(n.name) && IS.test(n.name.text) && !also.has(n.name.text)) own.add(n.name.text); }); // `const self = this`, or `(window: number) => …`
  const isIt = (n: ts.Node): boolean => ts.isIdentifier(n) && ((IS.test(n.text) && !own.has(n.text)) || also.has(n.text)), set = (e: ts.Node): void => { // the first name after it, so `app` for `g.app.shop = …`
    let x = strip(e); while (ts.isPropertyAccessExpression(x) || ts.isElementAccessExpression(x)) { const k = ts.isPropertyAccessExpression(x) ? x.name : strip(x.argumentExpression), isName = ts.isPropertyAccessExpression(x); x = strip(x.expression); if (isSame(x)) name(ts.isIdentifier(k) && !isName ? undefined : k); }
  };
  walk(f, (n) => {
    if (isSet(n)) { if (ts.isObjectLiteralExpression(n.left) || ts.isArrayLiteralExpression(n.left)) walk(n.left, set); else set(n.left); }
    if (!isIt(n) || (n.parent as { name?: ts.Node }).name === n) return; let at = up(n); while (isOneOf(at.parent) || (ts.isPropertyAccessExpression(at.parent) && IS.test(at.parent.name.text))) at = up(at.parent); const q = at.parent; // `Object.assign(globalThis, { shop })`, and what is given to something else
    if (ts.isCallExpression(q) && q.arguments[0] === at && ts.isPropertyAccessExpression(q.expression) && DEFINES.test(q.expression.name.text)) q.arguments.slice(1).forEach((a, i) => { const x = strip(a); if (ts.isObjectLiteralExpression(x)) { if (i === 0 || q.expression.getText(f).endsWith('assign')) x.properties.forEach((y) => name(y.name)); } else if (i === 0) name(ts.isStringLiteralLike(x) ? x : undefined); });
    else if (!(ts.isPropertyAccessExpression(q) || ts.isElementAccessExpression(q) || ts.isTypeOfExpression(q) || ts.isTypeQueryNode(q) || ts.isVariableDeclaration(q) || ts.isParameter(q) || ts.isBindingElement(q) || (ts.isBinaryExpression(q) && !(isSet(q) && q.right === at && !ts.isIdentifier(strip(q.left)))))) to.any = true; // also `o.g = globalThis`
  });
}
/** Could a file with this text use one of those? */
export const usesGlobal = (text: string, { names, any }: Globals): boolean => any || (names.size > 0 && (WORD.test(text) || [...names].some((x) => new RegExp(`(?<![\\w$.])${x.replace(/\$/g, '\\$&')}(?![\\w$])`).test(text))));
