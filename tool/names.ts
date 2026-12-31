// Which names the Lean text may use, so that none of them can mean something else than in the TypeScript. Both translators
// keep three rules: a name of their own has a character that no TypeScript name has, a word that means something in Lean gets
// a `_`, and nothing inside a function is called like something at the top of a file.
import ts from 'typescript';

// Names of its own have a character that no TypeScript name has, a small digit: `v₁`.
export const small = (n: number) => String(n).replace(/\d/g, (d) => '₀₁₂₃₄₅₆₇₈₉'[Number(d)]);
// Words that mean something in Lean, or that stand in what is written here.
export const WORDS = `at by do else end from fun have if in let match open show some none then where with and or not true false decide using calc suffices obtain this sorry admit
  def theorem lemma instance structure class abbrev example inductive coinductive axiom opaque variable universe namespace section import export private protected public meta mutual noncomputable partial unsafe
  nomatch nofun return for while repeat break continue try catch finally throw mut unless assert notation infix infixl infixr prefix postfix syntax macro macro_rules elab elab_rules declare_syntax_cat set_option attribute deriving extends
  termination_by decreasing_by forall exists rec Type Prop Sort Int Nat Rat Bool String List Option Unit Big Js Awaitproof`.split(/\s+/);

/** The names at the top of these files: functions, variables, and what is imported. */
export const topNames = (files: readonly ts.SourceFile[]): string[] => files.flatMap((f) => f.statements.flatMap((x) => {
  if (ts.isVariableStatement(x)) return x.declarationList.declarations.flatMap((d) => bound(d.name));
  if ((ts.isFunctionDeclaration(x) || ts.isClassDeclaration(x) || ts.isEnumDeclaration(x)) && x.name) return [x.name.text];
  const c = ts.isImportDeclaration(x) ? x.importClause : undefined, n = c?.namedBindings;
  return [...(c?.name ? [c.name.text] : []), ...(n ? (ts.isNamespaceImport(n) ? [n.name.text] : n.elements.map((e) => e.name.text)) : [])];
}));
const bound = (n: ts.BindingName): string[] => (ts.isIdentifier(n) ? [n.text] : n.elements.flatMap((e) => (ts.isOmittedExpression(e) ? [] : bound(e.name))));

/** Whether other files get something else than `s` when they ask this file for `name`, as with `export { g as f }`. */
export function exportedElse(file: ts.SourceFile, checker: ts.TypeChecker, name: string, s: ts.Symbol): boolean {
  const m = checker.getSymbolAtLocation(file), out = m && checker.getExportsOfModule(m).find((x) => x.name === name), of = out && out.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(out) : out;
  return !!of && of !== s && (!of.declarations?.length || of.declarations[0] !== s.declarations?.[0]);
}

/** Calls `found` where one of these gets another value: a changed function would not be the one that was read. */
export function changed(files: readonly ts.SourceFile[], checker: ts.TypeChecker, names: ReadonlySet<ts.Symbol>, found: (n: ts.Node) => void): void {
  const K = ts.SyntaxKind;
  const written = (n: ts.Node): void => { // the names in what stands on the left of an `=`
    if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) return;
    if (ts.isIdentifier(n)) { const s = ts.isShorthandPropertyAssignment(n.parent) ? checker.getShorthandAssignmentValueSymbol(n.parent) : checker.getSymbolAtLocation(n), of = s && s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s; if (of && names.has(of)) found(n); }
    ts.forEachChild(n, written);
  };
  const look = (n: ts.Node): void => {
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= K.FirstAssignment && n.operatorToken.kind <= K.LastAssignment) written(n.left);
    if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === K.PlusPlusToken || n.operator === K.MinusMinusToken)) written(n.operand);
    if ((ts.isForOfStatement(n) || ts.isForInStatement(n)) && !ts.isVariableDeclarationList(n.initializer)) written(n.initializer);
    ts.forEachChild(n, look);
  };
  files.forEach(look);
}

/** Whether this stands where something is written: on the left of an `=`, also inside of `[x, { y }] = …`, with `++`, in `for (x of …)`, or after `delete`. */
export function isWritten(n: ts.Node): boolean {
  const K = ts.SyntaxKind, p = n.parent;
  if (ts.isBinaryExpression(p)) return p.left === n && p.operatorToken.kind >= K.FirstAssignment && p.operatorToken.kind <= K.LastAssignment;
  if (ts.isPrefixUnaryExpression(p) || ts.isPostfixUnaryExpression(p)) return p.operator === K.PlusPlusToken || p.operator === K.MinusMinusToken;
  if (ts.isForOfStatement(p) || ts.isForInStatement(p)) return p.initializer === n;
  if (ts.isDeleteExpression(p)) return true;
  return (ts.isParenthesizedExpression(p) || ts.isAsExpression(p) || ts.isNonNullExpression(p) || ts.isSatisfiesExpression(p) || ts.isTypeAssertionExpression(p) || ts.isArrayLiteralExpression(p) || ts.isObjectLiteralExpression(p) || ts.isSpreadElement(p) || ts.isSpreadAssignment(p)
    || (ts.isPropertyAssignment(p) && p.initializer === n) || (ts.isShorthandPropertyAssignment(p) && p.name === n)) && isWritten(p);
}

/** Calls `found` where one of these objects is used in any other way than to read one of its fields: something else could
    change it, or hand it to somebody who does. */
export function onlyRead(files: readonly ts.SourceFile[], checker: ts.TypeChecker, objects: ReadonlySet<ts.Symbol>, found: (n: ts.Node) => void): void {
  const isField = (n: ts.Node): n is ts.PropertyAccessExpression | ts.ElementAccessExpression => ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n);
  const simple = ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike | ts.TypeFlags.BigIntLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.Undefined | ts.TypeFlags.Null;
  // a field that is an object itself must not get out either: only what is in it, down to something that can't be changed, or an arrow function that is called, which has no `this`
  const inside = (n: ts.Node): boolean => {
    let at = n; for (let p = at.parent; (isField(p) && p.expression === at) || ts.isNonNullExpression(p); p = at.parent) at = p;
    const t = checker.getTypeAtLocation(at); const d = ts.isPropertyAccessExpression(at) ? checker.getSymbolAtLocation(at.name)?.declarations : undefined;
    if (ts.isCallExpression(at.parent) && at.parent.expression === at) return !!d?.length && d.every((x) => ts.isPropertyAssignment(x) && ts.isArrowFunction(x.initializer));
    return (t.isUnion() ? t.types : [t]).every((x) => !!(x.flags & simple));
  };
  const look = (n: ts.Node): void => {
    if (ts.isTypeNode(n) || ts.isImportDeclaration(n) || ts.isExportDeclaration(n)) return;
    if (ts.isIdentifier(n)) {
      const s = ts.isShorthandPropertyAssignment(n.parent) ? checker.getShorthandAssignmentValueSymbol(n.parent) : checker.getSymbolAtLocation(n), of = s && s.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(s) : s;
      if (of && objects.has(of) && !(ts.isVariableDeclaration(n.parent) && n.parent.name === n)) {
        const it = ts.isPropertyAccessExpression(n.parent) && n.parent.name === n ? n.parent : n, read = it.parent;
        if (!(isField(read) && read.expression === it) || isWritten(read) || !inside(it)) found(n);
      }
    }
    ts.forEachChild(n, look);
  };
  files.forEach(look);
}
