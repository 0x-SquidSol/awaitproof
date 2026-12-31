// Writes a TypeScript file down in Lean, as the syntax that `lean/Awaitproof/Source.lean` gives a meaning to. Node takes the types out
// and says whether what is left is JavaScript, and that is what is written down. What has no place there becomes `other`, with which
// nothing can be proved, or the file is refused.
//
//   node tool/source.ts examples/percolator/records.json
import fs from 'node:fs';
import { stripTypeScriptTypes } from 'node:module';
import path from 'node:path';
import ts from 'typescript';
import { Refused } from './formulas.ts';

type Config = { root: string; from: string; source: { file: string; out: string; name: string }[] };
const K = ts.SyntaxKind, ascii = (s: string) => /^[ -~]*$/.test(s), quoted = (s: string) => `"${s.replace(/[\\"]/g, '\\$&')}"`;
const OPS: Partial<Record<ts.SyntaxKind, string>> = { [K.PlusToken]: '+', [K.MinusToken]: '-', [K.AsteriskToken]: '*', [K.SlashToken]: '/', [K.LessThanLessThanToken]: '<<', [K.LessThanToken]: '<', [K.LessThanEqualsToken]: '<=', [K.GreaterThanToken]: '>', [K.GreaterThanEqualsToken]: '>=', [K.EqualsEqualsEqualsToken]: '===', [K.ExclamationEqualsEqualsToken]: '!==' };

/** What Node runs of a file: without the types, which leaves everything else in its place. */
async function javascript(text: string): Promise<string> {
  let js: string; try { js = stripTypeScriptTypes(text); } catch (e) { throw new Refused(`Node doesn't take it: ${(e as Error).message}`); }
  // Node reads a whole file before it looks for what it imports, and runs it after that. The last import is never found, so nothing runs.
  try { await import('data:text/javascript;base64,' + Buffer.from(js + '\nimport "node:nothing-with-this-name";').toString('base64')); } catch (e) { if (!(e instanceof SyntaxError)) return js; throw new Refused(`Node doesn't take it: ${e.message}`); }
  throw new Refused('Node ran the file, instead of only reading it');
}

export async function source(text: string, name: string): Promise<string> {
  const js = await javascript(text), file = ts.createSourceFile('a.js', js, ts.ScriptTarget.ES2022, true, ts.ScriptKind.JS), stop = (why: string, n: ts.Node): never => { throw new Refused(`line ${file.getLineAndCharacterOfPosition(n.getStart()).line + 1}: ${why}\n    ${n.getText().split('\n')[0].slice(0, 140)}`); };
  const wrong = (file as unknown as { parseDiagnostics: ts.Diagnostic[] }).parseDiagnostics[0]; if (wrong) throw new Refused(`not JavaScript: ${ts.flattenDiagnosticMessageText(wrong.messageText, ' ')}`);
  const other = (n: ts.Node) => `(.other ${quoted(n.getText().replace(/\s+/g, ' ').replace(/[^ -~]/g, '?').slice(0, 60))})`, list = (l: readonly string[]) => `[${l.join(', ')}]`;
  const id = (n: ts.Node): string => (ts.isIdentifier(n) && ascii(n.text) ? quoted(n.text) : stop('this name is outside the subset', n));
  const bare = (e: ts.Expression): ts.Expression => (ts.isParenthesizedExpression(e) ? bare(e.expression) : e);

  const pat = (n: ts.BindingName): string | undefined => {
    if (ts.isIdentifier(n)) return `(.name ${id(n)})`;
    if (ts.isObjectBindingPattern(n)) { const parts = n.elements.map((e) => { const x = e.propertyName ?? e.name, p = e.initializer || e.dotDotDotToken || !ts.isIdentifier(x) || !ascii(x.text) ? undefined : pat(e.name); return p && `(${quoted((x as ts.Identifier).text)}, ${p})`; }); return parts.every((p) => p !== undefined) ? `(.obj ${list(parts)})` : undefined; }
    const parts = n.elements.map((e) => { if (ts.isOmittedExpression(e)) return 'none'; const p = e.initializer || e.dotDotDotToken ? undefined : pat(e.name); return p && `some ${p}`; }); return parts.every((p) => p !== undefined) ? `(.list ${list(parts)})` : undefined;
  };
  /** Is a name made here in another way than with a `const` that has a place? It hides that name from the first line on, also below a `return`. */
  const hides = (n: ts.Node): boolean => {
    if (ts.isArrowFunction(n) || ts.isFunctionExpression(n)) return false; if (ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n) || ts.isEnumDeclaration(n) || ts.isModuleDeclaration(n) || ts.isImportEqualsDeclaration(n)) return true;
    if (ts.isVariableDeclarationList(n) && ((n.flags & ts.NodeFlags.BlockScoped) !== ts.NodeFlags.Const || !n.declarations.every((d) => pat(d.name)))) return true; return ts.forEachChild(n, (c) => hides(c) || undefined) ?? false;
  };
  /** Parameters and body, or `undefined` for a kind of function that has no place. */
  const fn = (f: ts.ArrowFunction | ts.FunctionDeclaration): string | undefined => {
    if (f.body && hides(f.body)) return undefined; if (f.asteriskToken || f.modifiers?.some((m) => m.kind === K.AsyncKeyword) || !f.body) return undefined;
    const ps = f.parameters.map((p) => { const x = p.dotDotDotToken || p.name.getText() === 'this' ? undefined : pat(p.name); return x && `.mk ${x} ${p.initializer ? `(some ${exp(p.initializer)})` : 'none'}`; }); if (!ps.every((p) => p !== undefined)) return undefined;
    return `${list(ps)} ${ts.isBlock(f.body) ? stmts(f.body.statements) : `[.ret (some ${exp(f.body)})]`}`;
  };
  const items = (l: readonly ts.Expression[]) => list(l.map((e) => (ts.isSpreadElement(e) ? `.spread ${exp(e.expression)}` : `.one ${exp(e)}`)));
  function exp(node: ts.Expression): string {
    const e = bare(node);
    if (ts.isNumericLiteral(e)) return /^\d+$/.test(e.text) ? `(.num ${e.text})` : other(e);
    if (ts.isBigIntLiteral(e)) return `(.big ${BigInt(e.text.slice(0, -1).replaceAll('_', ''))})`;
    if (ts.isStringLiteral(e)) return ascii(e.text) ? `(.str ${quoted(e.text)})` : other(e);
    if (e.kind === K.TrueKeyword || e.kind === K.FalseKeyword) return `(.bool ${e.kind === K.TrueKeyword})`;
    if (e.kind === K.NullKeyword) return '.null';
    if (ts.isIdentifier(e)) return `(.var ${id(e)})`;
    if (ts.isArrayLiteralExpression(e)) return `(.list ${items(e.elements)})`;
    if (ts.isObjectLiteralExpression(e)) {
      const parts = e.properties.map((p) => (ts.isSpreadAssignment(p) ? `.spread ${exp(p.expression)}` : ts.isShorthandPropertyAssignment(p) ? `.field ${id(p.name)} (.var ${id(p.name)})`
        : ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name)) && ascii(p.name.text) ? `.field ${quoted(p.name.text)} ${exp(p.initializer)}` : undefined)); return parts.every((p) => p !== undefined) ? `(.obj ${list(parts)})` : other(e);
    }
    if (ts.isArrowFunction(e)) { const f = fn(e); return `(.fn ${f ?? `[] [.other ${other(e).slice(8, -1)}]`})`; } // making it does nothing, and nothing is known about calling it
    if (ts.isPropertyAccessExpression(e)) return e.questionDotToken || !ts.isIdentifier(e.name) ? other(e) : `(.get ${exp(e.expression)} ${id(e.name)})`;
    if (ts.isElementAccessExpression(e)) return e.questionDotToken ? other(e) : `(.at_ ${exp(e.expression)} ${exp(e.argumentExpression)})`;
    if (ts.isCallExpression(e)) {
      const c = bare(e.expression); if (e.questionDotToken || c.kind === K.ImportKeyword || c.kind === K.SuperKeyword) return other(e);
      if (ts.isPropertyAccessExpression(c)) return c.questionDotToken || !ts.isIdentifier(c.name) ? other(e) : `(.method ${exp(c.expression)} ${id(c.name)} ${items(e.arguments)})`;
      return ts.isElementAccessExpression(c) ? other(e) : `(.call ${exp(c)} ${items(e.arguments)})`;
    }
    if (ts.isNewExpression(e)) return ts.isIdentifier(e.expression) ? `(.new_ ${id(e.expression)} ${items(e.arguments ?? [])})` : other(e);
    if (ts.isPrefixUnaryExpression(e)) return e.operator === K.ExclamationToken ? `(.not ${exp(e.operand)})` : e.operator === K.MinusToken ? `(.neg ${exp(e.operand)})` : other(e);
    if (ts.isConditionalExpression(e)) return `(.cond ${exp(e.condition)} ${exp(e.whenTrue)} ${exp(e.whenFalse)})`;
    if (ts.isBinaryExpression(e)) {
      const op = e.operatorToken.kind, a = () => `${exp(e.left)} ${exp(e.right)}`, sign = OPS[op];
      return op === K.AmpersandAmpersandToken ? `(.and ${a()})` : op === K.BarBarToken ? `(.or ${a()})` : op === K.QuestionQuestionToken ? `(.orElse ${a()})` : sign ? `(.op "${sign}" ${a()})` : other(e);
    }
    return other(e);
  }
  /** What is worked out for the text of an error. */
  const told = (e: ts.Expression): ts.Expression[] => { const x = bare(e); return ts.isTemplateExpression(x) ? x.templateSpans.flatMap((s) => told(s.expression)) : ts.isNoSubstitutionTemplateLiteral(x) ? [] : [x]; };
  const block = (s: ts.Statement): string => (ts.isBlock(s) ? stmts(s.statements) : stmts([s]));
  function stmts(l: readonly ts.Statement[]): string { return list(l.flatMap(stmt)); }
  function stmt(s: ts.Statement): string[] {
    if (ts.isEmptyStatement(s)) return [];
    if (ts.isVariableStatement(s) && (s.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const) return s.declarationList.declarations.map((d) => { const p = pat(d.name); return p && d.initializer ? `.const ${p} ${exp(d.initializer)}` : `.other ${other(d).slice(8, -1)}`; });
    if (ts.isReturnStatement(s)) return [s.expression ? `.ret (some ${exp(s.expression)})` : '.ret none'];
    if (ts.isExpressionStatement(s)) return [`.exp ${exp(s.expression)}`];
    if (ts.isIfStatement(s)) return [`.if_ ${exp(s.expression)} ${block(s.thenStatement)} ${s.elseStatement ? block(s.elseStatement) : '[]'}`];
    if (ts.isBlock(s)) return [`.block ${stmts(s.statements)}`];
    if (ts.isSwitchStatement(s)) { const cs = s.caseBlock.clauses.map((c) => (ts.isCaseClause(c) && ts.isStringLiteral(c.expression) && ascii(c.expression.text) ? `.mk ${quoted(c.expression.text)} ${stmts(c.statements)}` : undefined)); if (cs.every((c) => c !== undefined)) return [`.switch ${exp(s.expression)} ${list(cs)}`]; }
    if (ts.isThrowStatement(s)) { const e = bare(s.expression); if (ts.isNewExpression(e) && ts.isIdentifier(e.expression) && e.expression.text === 'Error' && e.arguments?.length !== undefined) return [`.throw ${items(e.arguments.flatMap(told))}`]; }
    return [`.other ${other(s).slice(8, -1)}`];
  }

  const imports: string[] = [], outside: [string, string][] = [], body: string[] = [];
  const has = (s: ts.Statement, k: ts.SyntaxKind) => !!(ts.canHaveModifiers(s) && ts.getModifiers(s)?.some((m) => m.kind === k)), out = (s: ts.Statement, x: string) => { if (has(s, K.ExportKeyword)) outside.push([has(s, K.DefaultKeyword) ? 'default' : x, x]); };
  for (const s of file.statements) {
    if (ts.isEmptyStatement(s)) continue;
    if (ts.isImportDeclaration(s)) { const c = s.importClause, n = c?.namedBindings; const from = quoted((s.moduleSpecifier as ts.StringLiteral).text); if (!ascii(from)) stop('this import is outside the subset', s);
      if (c && !c.name && n && ts.isNamespaceImport(n)) imports.push(`⟨${id(n.name)}, ${from}, "*"⟩`);
      else if (!c || c.name || !n || !ts.isNamedImports(n) || !n.elements.length) stop('this import is outside the subset', s); else for (const e of n.elements) imports.push(`⟨${id(e.name)}, ${from}, ${id(e.propertyName ?? e.name)}⟩`); }
    else if (ts.isVariableStatement(s) && (s.declarationList.flags & ts.NodeFlags.BlockScoped) === ts.NodeFlags.Const) for (const d of s.declarationList.declarations) { const x = id(d.name); body.push(`.const ${x} ${exp(d.initializer ?? stop('this has no value', d))}`); out(s, x.slice(1, -1)); }
    else if (ts.isFunctionDeclaration(s) && s.name && s.body) { const x = id(s.name); body.push(`.func ${x} ${fn(s) ?? `[] [.other ${other(s).slice(8, -1)}]`}`); out(s, x.slice(1, -1)); }
    else if (ts.isExportDeclaration(s) && !s.moduleSpecifier && s.exportClause && ts.isNamedExports(s.exportClause)) { for (const e of s.exportClause.elements) outside.push([id(e.name).slice(1, -1), id(e.propertyName ?? e.name).slice(1, -1)]); }
    else if (ts.isExportAssignment(s) && !s.isExportEquals && ts.isIdentifier(s.expression)) outside.push(['default', id(s.expression).slice(1, -1)]);
    else stop('at the top of the file, only types, functions and `const`', s);
  }
  return `def ${name} : Awaitproof.Source.File where\n  imports := ${list(imports)}\n  exports := ${list(outside.map(([a, b]) => `("${a}", "${b}")`))}\n  body := [\n    ${body.join(',\n    ')}]\n`;
}

/** The same as `source`, for a project with a build step: refused if TypeScript's own compiler makes something else of the file than Node.
 *  They differ about `1 + 2 as any * 3`. One difference is allowed: by default the compiler also leaves out what is imported and never used
 *  as a value. Node keeps that, and then can't load the file if it was only a type. */
export async function sourceForBoth(text: string, name: string): Promise<string> {
  const options = { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ES2022 }, node = await source(text, name);
  const known = (t: string) => t.replace(/\.other "(\\.|[^"\\])*"/g, '.other'); // what isn't covered may be spaced differently
  const apart = (t: string) => { const all = known(t).split('\n'), at = all.findIndex((l) => l.startsWith('  imports := ')); return { imports: (all[at].match(/⟨[^⟩]*⟩/g) ?? []) as string[], rest: all.toSpliced(at, 1) }; };
  const a = apart(node);
  for (const verbatimModuleSyntax of [true, false]) {
    const b = apart(await source(ts.transpile(text, { ...options, verbatimModuleSyntax }), name)), at = a.rest.findIndex((l, i) => l !== b.rest[i]);
    if (at >= 0 || a.rest.length !== b.rest.length) throw new Refused(`TypeScript makes something else of this file than Node\n    ${a.rest[at]?.trim().slice(0, 140)}`);
    const gone = a.imports.filter((i) => !b.imports.includes(i)), isUsed = (i: string) => a.rest.some((l) => l.includes(i.slice(1, i.indexOf(','))));
    if (b.imports.some((i) => !a.imports.includes(i)) || gone.some((i) => verbatimModuleSyntax || isUsed(i))) throw new Refused(`TypeScript makes something else of the imports of this file than Node\n    ${gone[0] ?? ''}`);
  }
  return node;
}

if (process.argv[1] && import.meta.filename === path.resolve(process.argv[1])) {
  const at = path.resolve(process.argv[2]), config: Config = JSON.parse(fs.readFileSync(at, 'utf8')), dir = path.dirname(at); for (const s of config.source) fs.rmSync(path.resolve(dir, s.out), { force: true });
  try {
    for (const { file, out, name } of config.source) {
      const lean = await sourceForBoth(fs.readFileSync(path.resolve(dir, config.root, file), 'utf8'), name);
      fs.writeFileSync(path.resolve(dir, out), `import Awaitproof.Source\n/-!\n${file}, ${config.from}: its syntax, without the types.\nMade by awaitproof. Don't change it by hand.\n-/\n\n${lean}`); console.log(`written down: ${file}`);
    }
  } catch (e) { if (!(e instanceof Refused)) throw e; console.error('REFUSED ' + e.message); process.exit(1); }
}
