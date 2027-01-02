// The files in the folder that tsconfig.json leaves out, such as a script or JavaScript. They aren't a part of the program, and can use it all the same:
// `import { shop } from './app.js'`. So those that do are read as well.
import fs from 'node:fs';
import path from 'node:path';
import ts from 'typescript';
import { type Globals, globalsOf, usesGlobal } from './globals.ts';
import { isUnclear, type Load, loadsOf } from './loads.ts';

const ANY = 'awaitproof:any-', SKIP = new Set(['node_modules', '.git', '.lake', '.next', '.nuxt', '.svelte-kit', '.turbo', '.cache', '.yarn', '.vercel']), JS = /\.[cm]?jsx?$/;
type Ask = { root: string; tsconfig: ts.ParsedCommandLine; known: Set<string>; sources: readonly ts.SourceFile[]; isIgnored: (file: string) => boolean; read: (file: string) => string | undefined };
/** What one import can load. `from`, `to`: where it stands in the file. `at`, `end`: the same, in the text that TypeScript gets for a file that is left out. */
export type Loaded = { from: number; to: number; at: number; end: number; files: string[]; whole: boolean };
/** `files`: all that are left out. `using`: those that use the program, also by way of another one. `made`: what `tsc` makes, and from which file. `madeFrom`: the file that an import of something made stands for. `loads`: the imports in each file, also of the program, that don't say with a plain text what they load, and what that can be. `globals`: what the program puts where every file can use it. `load`: the program with more files in it. */
export type LeftOut = { files: string[]; using: string[]; made: Map<string, string>; madeFrom: (spec: string, name: string, to?: string) => string | undefined; loads: Map<string, Loaded[]>; globals: Globals; load: (names: string[], host: ts.CompilerHost) => ts.Program };

export function leftOut({ root, tsconfig, known, sources, isIgnored, read }: Ask): LeftOut {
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

  // What an import that isn't a plain text can load: one file, or each one that begins like that. It is written down as one that TypeScript knows: `import('../src/shop.js')`, or an import of `ANY` with all that it can be.
  const own = [...known].filter((x) => !x.includes('/node_modules/') && !x.endsWith('.d.ts')), changed = new Map<string, string>(), all = new Map<string, Loaded[]>(), any = new Map<string, string>(), put = (name: string, l: Loaded) => all.set(name, [...(all.get(name) ?? []), l]), aliases = [...Object.keys(tsconfig.options.paths ?? {}).map((k) => k.split('*')[0]), '#'];
  const found = (name: string, l: Load): { files: string[]; spec?: string } => {
    const isPath = /^\.{1,2}(\/|$)/.test(l.text) || path.isAbsolute(l.text), at = isPath ? path.resolve(path.dirname(name), l.text).replace(/\\/g, '/') + (/\/$/.test(l.text) ? '/' : '') : ''; if (l.whole && !isPath) return { files: [] }; // a package
    if (l.whole) { const spec = path.relative(path.dirname(name), at).replace(/\\/g, '/').replace(/^(?!\.)/, './'), to = madeFrom(spec, name, ts.resolveModuleName(spec, name, options, ts.sys).resolvedModule?.resolvedFileName); return to ? { files: [abs(to)], spec } : { files: [] }; }
    if (l.text && !isPath && !aliases.some((a) => a && (l.text.startsWith(a) || a.startsWith(l.text)))) return { files: [] }; const l2 = [...new Set([...own.filter((x) => x.startsWith(at)), ...[...made].filter(([x]) => x.startsWith(at)).map(([, x]) => abs(x)), ...files.filter((x) => x !== name && x.startsWith(at))])]; if (!l2.length) return { files: [] };
    const text = l2.map((x) => `export * from ${JSON.stringify(x)};\n`).join(''); if (!any.has(text)) any.set(text, `${ANY}${any.size + 1}`); return { files: l2, spec: any.get(text)! };
  };
  const change = (name: string, f: ts.SourceFile, to: Set<string>): void => {
    let text = '', end = 0; for (const l of loadsOf(f, name, abs('.'))) {
      const { files, spec } = found(name, l); if (!spec || l.from < end) continue; files.forEach((x) => to.add(x)); text += f.text.slice(end, l.from); end = l.to; const s = JSON.stringify(spec), t = `${l.kind === 'given' ? '(...x: any[]) => ' : ''}typeof import(${s})`, as = l.kind === 'import' ? s : JS.test(name) ? `(/** @type {${t}} */ (null))` : `(null as unknown as ${t})`;
      put(name, { from: l.from, to: l.to, at: text.length, end: text.length + as.length, files, whole: l.whole }); text += as + '\n'.repeat(f.text.slice(l.from, l.to).split('\n').length - 1);
    }
    if (end) changed.set(name, text + f.text.slice(end));
  };
  // A file of the program stays as it is
  for (const name of own) { const text = read(name); if (text && isUnclear(text)) for (const l of loadsOf(ts.createSourceFile(name, text, ts.ScriptTarget.Latest), name, abs('.'))) { const { files } = found(name, l); if (files.length) put(name, { from: l.from, to: l.to, at: l.from, end: l.to, files, whole: l.whole }); } }

  // what each of them imports, but for types
  const imports = new Map(files.map((name) => {
    const f = ts.createSourceFile(name, read(name) ?? '', ts.ScriptTarget.Latest), to = new Set<string>(); change(name, f, to); const add = (n: ts.Node | undefined): void => { if (!n || !ts.isStringLiteralLike(n)) return; const at = madeFrom(n.text, name, ts.resolveModuleName(n.text, name, options, ts.sys).resolvedModule?.resolvedFileName); if (at) to.add(abs(at)); };
    const look = (n: ts.Node): void => {
      if (ts.isImportDeclaration(n) ? !n.importClause?.isTypeOnly : ts.isExportDeclaration(n) && !n.isTypeOnly) add((n as ts.ImportDeclaration).moduleSpecifier); if (ts.isImportEqualsDeclaration(n) && !n.isTypeOnly && ts.isExternalModuleReference(n.moduleReference)) add(n.moduleReference.expression);
      if (ts.isCallExpression(n) && (n.expression.kind === ts.SyntaxKind.ImportKeyword || (ts.isIdentifier(n.expression) && n.expression.text === 'require'))) add(n.arguments[0]); ts.forEachChild(n, look);
    }; look(f); return [name, to] as const;
  }));
  // `globalThis.shop = shop` in the program: then it takes no import to use it
  const globals: Globals = { names: new Set(), any: false }, isOwn = new Set(own); if (files.length) for (const f of sources) if (isOwn.has(abs(f.fileName))) globalsOf(f, globals);
  const using = new Set(files.filter((name) => usesGlobal(read(name) ?? '', globals))); for (let size = -1; size !== using.size;) { size = using.size; for (const [name, to] of imports) if ([...to].some((x) => (known.has(x) && !x.includes('/node_modules/')) || using.has(x))) using.add(name); }

  // A file of the program is read as before: if it imports JavaScript and tsconfig.json doesn't allow that, nothing is known about that.
  const anyFile = (x: string): string => abs(`${x.replace(':', '-')}.ts`), load = (names: string[], host: ts.CompilerHost): ts.Program => ts.createProgram(names, options, { ...host, getSourceFile: (f, v, ...r) => { const text = changed.get(f) ?? [...any].find(([, x]) => f === anyFile(x))?.[0]; return text === undefined ? host.getSourceFile(f, v, ...r) : ts.createSourceFile(f, text, v, true); }, resolveModuleNameLiterals: (specs, name, to, _, file) => specs.map((s) => {
    if (s.text.startsWith(ANY)) return { resolvedModule: { resolvedFileName: anyFile(s.text), extension: '.ts', isExternalLibraryImport: false } };
    const mode = ts.getModeForUsageLocation(file, s, options), inProgram = known.has(abs(name)), found = ts.resolveModuleName(s.text, name, inProgram ? tsconfig.options : options, host, undefined, to, mode), at = found.resolvedModule?.resolvedFileName;
    if (inProgram) return at && JS.test(at) && !tsconfig.options.allowJs ? { resolvedModule: undefined } : found;
    const own = madeFrom(s.text, name, at); return own && own !== at ? { resolvedModule: { resolvedFileName: own, extension: path.extname(own), isExternalLibraryImport: false } } : found;
  }) });
  return { files, using: [...using], made, madeFrom, loads: all, globals, load };
}
