// The files in the folder that tsconfig.json leaves out, such as a script or JavaScript. They aren't a part of the program, and can use it all the same:
// `import { shop } from './app.js'`. So those that do are read as well.
import fs from 'node:fs';
import path from 'node:path';
import ts from 'typescript';

const SKIP = new Set(['node_modules', '.git', '.lake', '.next', '.nuxt', '.svelte-kit', '.turbo', '.cache', '.yarn', '.vercel']), JS = /\.[cm]?jsx?$/;
type Ask = { root: string; tsconfig: ts.ParsedCommandLine; known: Set<string>; isIgnored: (file: string) => boolean; read: (file: string) => string | undefined };
/** `files`: all that are left out. `using`: those that use the program, also by way of another one. `made`: what `tsc` makes, and from which file. `madeFrom`: the file that an import of something made stands for. `load`: the program with more files in it. */
export type LeftOut = { files: string[]; using: string[]; made: Map<string, string>; madeFrom: (spec: string, name: string, to?: string) => string | undefined; load: (names: string[], host: ts.CompilerHost) => ts.Program };

export function leftOut({ root, tsconfig, known, isIgnored, read }: Ask): LeftOut {
  const abs = (f: string) => path.resolve(root, f).replace(/\\/g, '/'), options: ts.CompilerOptions = { ...tsconfig.options, allowJs: true }, files: string[] = [], made = new Map<string, string>();
  // `dist/things.js` is `src/things.ts`, also if it isn't there now
  const outDir = tsconfig.options.outDir && abs(tsconfig.options.outDir), whole = { ...tsconfig, options: { ...tsconfig.options, configFilePath: abs('tsconfig.json') } };
  for (const f of tsconfig.fileNames) try { for (const x of ts.getOutputFileNames(whole, f, !ts.sys.useCaseSensitiveFileNames)) if (/\.[cm]?[jt]sx?$/.test(x)) made.set(abs(x), f); } catch { /* it makes nothing of this one */ }
  const madeFrom = (spec: string, name: string, to?: string): string | undefined => {
    if (outDir && name.startsWith(`${outDir}/`)) return to; const at = to && abs(to); if (at && !made.has(at)) return to; if (at) return made.get(at); if (!/^\.{1,2}(\/|$)/.test(spec)) return undefined;
    const x = path.resolve(path.dirname(name), spec).replace(/\\/g, '/'); return ['', '.js', '.mjs', '.cjs', '/index.js', '/index.mjs', '/index.cjs'].map((e) => made.get(x + e)).find(Boolean);
  };
  const go = (dir: string): void => { for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    const at = `${dir}/${e.name}`; if (isIgnored(at)) continue; if (e.isDirectory()) { if (!SKIP.has(e.name)) go(at); continue; }
    if (!/(?<!\.d)\.[cm]?[jt]sx?$/.test(e.name) || known.has(at) || made.has(at) || known.has(at.replace(/js(x?)$/, 'ts$1')) || known.has(at.replace(/js$/, 'tsx'))) continue; files.push(at); // `a.js` next to `a.ts` is what was made from it
  } };
  go(abs('.'));

  // what each of them imports, but for types
  const imports = new Map(files.map((name) => {
    const f = ts.createSourceFile(name, read(name) ?? '', ts.ScriptTarget.Latest), to = new Set<string>(), add = (n: ts.Node | undefined): void => { if (!n || !ts.isStringLiteralLike(n)) return; const at = madeFrom(n.text, name, ts.resolveModuleName(n.text, name, options, ts.sys).resolvedModule?.resolvedFileName); if (at) to.add(abs(at)); };
    const look = (n: ts.Node): void => {
      if (ts.isImportDeclaration(n) ? !n.importClause?.isTypeOnly : ts.isExportDeclaration(n) && !n.isTypeOnly) add((n as ts.ImportDeclaration).moduleSpecifier); if (ts.isImportEqualsDeclaration(n) && !n.isTypeOnly && ts.isExternalModuleReference(n.moduleReference)) add(n.moduleReference.expression);
      if (ts.isCallExpression(n) && (n.expression.kind === ts.SyntaxKind.ImportKeyword || (ts.isIdentifier(n.expression) && n.expression.text === 'require'))) add(n.arguments[0]); ts.forEachChild(n, look);
    }; look(f); return [name, to] as const;
  }));
  const using = new Set<string>(); for (let size = -1; size !== using.size;) { size = using.size; for (const [name, to] of imports) if ([...to].some((x) => (known.has(x) && !x.includes('/node_modules/')) || using.has(x))) using.add(name); }

  // A file of the program is read as before: if it imports JavaScript and tsconfig.json doesn't allow that, nothing is known about that.
  const load = (names: string[], host: ts.CompilerHost): ts.Program => ts.createProgram(names, options, { ...host, resolveModuleNameLiterals: (specs, name, to, _, file) => specs.map((s) => {
    const mode = ts.getModeForUsageLocation(file, s, options), inProgram = known.has(abs(name)), found = ts.resolveModuleName(s.text, name, inProgram ? tsconfig.options : options, host, undefined, to, mode), at = found.resolvedModule?.resolvedFileName;
    if (inProgram) return at && JS.test(at) && !tsconfig.options.allowJs ? { resolvedModule: undefined } : found;
    const own = madeFrom(s.text, name, at); return own && own !== at ? { resolvedModule: { resolvedFileName: own, extension: path.extname(own), isExternalLibraryImport: false } } : found;
  }) });
  return { files, using: [...using], made, madeFrom, load };
}
