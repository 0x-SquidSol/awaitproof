// Gets the files of percolator-cli that are read, at one fixed commit. They stay out of this repository.
import fs from 'node:fs';
import path from 'node:path';
const COMMIT = '6cd66cb429347230394059178acc47842c77eb0e', to = path.join(import.meta.dirname, 'source/src/next');
fs.mkdirSync(to, { recursive: true });
await Promise.all(['keeper.ts', 'records.ts', 'wire.ts', 'core.ts'].map(async (f) => {
  const r = await fetch(`https://raw.githubusercontent.com/aeyakovenko/percolator-cli/${COMMIT}/src/next/${f}`); if (!r.ok) throw new Error(`${f}: ${r.status}`);
  fs.writeFileSync(path.join(to, f), await r.text());
}));
console.log(`percolator-cli at ${COMMIT}`);
