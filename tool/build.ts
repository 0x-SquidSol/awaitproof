// Makes `dist`, the same tool as JavaScript: Node doesn't run TypeScript from inside `node_modules`.
//   node tool/build.ts
import fs from 'node:fs';
import path from 'node:path';
import ts from 'typescript';

const out = path.join(import.meta.dirname, '../dist'); fs.rmSync(out, { recursive: true, force: true }); fs.mkdirSync(out);
for (const file of fs.readdirSync(import.meta.dirname)) {
  if (!file.endsWith('.ts') || file === 'build.ts') continue;
  const options = { target: ts.ScriptTarget.ES2024, module: ts.ModuleKind.ESNext, verbatimModuleSyntax: true, rewriteRelativeImportExtensions: true };
  fs.writeFileSync(path.join(out, file.replace(/\.ts$/, '.js')), ts.transpileModule(fs.readFileSync(path.join(import.meta.dirname, file), 'utf8'), { fileName: file, compilerOptions: options }).outputText);
}
