// Changes to records.ts: some that make it wrong, some that don't, and some that `tool/records.ts` has to refuse.
export type Case = [name: string, from: string, to: string];
/** What makes it wrong, and where the proof has to be lost then: in all of these theorems. With `readMarket` and `readPortfolio`
 * it is the translation itself that Lean doesn't take, because a field doesn't have the width any more that its type has. */
export type Wrong = [...Case, loses: string];
export const BAD: Wrong[] = [
  ['reads the price from the next field', 'markPrice: ["u64", 280]', 'markPrice: ["u64", 288]', 'market_read'],
  ['swaps the two indexes', 'kLong: ["u64", 304], kShort: ["u64", 312]', 'kLong: ["u64", 312], kShort: ["u64", 304]', 'market_read'],
  ['swaps the owner and the DEX', 'dex: ["pubkey", 8], owner: ["pubkey", 40]', 'dex: ["pubkey", 40], owner: ["pubkey", 8]', 'portfolio_read'],
  ['swaps two sums of a portfolio', 'totalMm: ["u64", 120], totalIm: ["u64", 128]', 'totalMm: ["u64", 128], totalIm: ["u64", 120]', 'portfolio_read'],
  ['swaps two fields of a position', 'entryK: ["u64", 56], posPnl: ["u64", 64]', 'entryK: ["u64", 64], posPnl: ["u64", 56]', 'portfolio_read'],
  ['one byte off', 'capital: ["u64", 104]', 'capital: ["u64", 105]', 'portfolio_read'],
  ['reads one byte of two', 'case "u16": return data.readUInt16LE(o)', 'case "u16": return data.readUInt8(o)', 'readMarket readPortfolio'],
  ['reads four bytes of eight', 'case "u64": return data.readBigUInt64LE(o)', 'case "u64": return data.readUInt32LE(o)', 'readMarket readPortfolio'],
  ['a key of 31 bytes', 'o + 32)', 'o + 31)', 'market_read portfolio_read'],
  ['a key that starts late', 'subarray(o, o + 32)', 'subarray(o + 1, o + 33)', 'market_read portfolio_read'],
  ['forgets where the record starts', 'const o = base + at;', 'const o = at;', 'portfolio_read'],
  ['forgets the size', 'data.length === size && ', '', 'market_read portfolio_read'],
  ['forgets the first letters', ' && data.toString("latin1", 0, 4) === magic', '', 'market_read portfolio_read'],
  ['looks at three letters', 'data.toString("latin1", 0, 4) === magic', 'data.toString("latin1", 0, 3) === "MKT"', 'market_read portfolio_read'],
  ['takes a portfolio for a market', 'reader("MKTP", MARKET)', 'reader("PFLO", MARKET)', 'market_read'],
  ['takes any account', 'if (!isRecord(data, size, magic)) throw', 'if (isRecord(data, size, magic)) throw', 'market_read portfolio_read'],
  ['a wrong width', 'u64: 8, pubkey', 'u64: 4, pubkey', 'market_read portfolio_read'],
  ['the size of the header only', 'reader("PFLO", PORTFOLIO, PORTFOLIO_SIZE)', 'reader("PFLO", PORTFOLIO)', 'portfolio_read'],
  ['seven places', 'MAX_LEGS = 8', 'MAX_LEGS = 7', 'portfolio_read'],
  ['looks at seven places', '{ length: MAX_LEGS }', '{ length: 7 }', 'portfolio_read'],
  ['forgets the header before the places', 'sizeOf(PORTFOLIO) + place * LEG_SIZE', 'place * LEG_SIZE', 'portfolio_read'],
  ['every place is the first', 'sizeOf(PORTFOLIO) + place * LEG_SIZE', 'sizeOf(PORTFOLIO)', 'portfolio_read'],
  ['places that are too close', 'place * LEG_SIZE)', 'place * 88)', 'portfolio_read'],
  ['the free places', 'l.active !== 0', 'l.active === 0', 'portfolio_read'],
  ['only places with a side', 'l.active !== 0', 'l.side !== 0', 'portfolio_read'],
  ['only places that say 1', 'l.active !== 0', 'l.active === 1', 'portfolio_read'],
  ['also the free places', '.filter((l) => l.active !== 0)', '', 'portfolio_read'],
  ['counts the places from one', ', place,\n  }))', ', place: place + 1,\n  }))', 'portfolio_read'],
  ['turns the places around', 'sizeOf(PORTFOLIO) + place * LEG_SIZE', 'sizeOf(PORTFOLIO) + (7 - place) * LEG_SIZE', 'portfolio_read'],
];
export const FINE: Case[] = [
  ['fields in another order', 'kLong: ["u64", 304], kShort: ["u64", 312]', 'kShort: ["u64", 312], kLong: ["u64", 304]'],
  ['the end of a key written differently', 'data.subarray(o, o + 32)', 'data.subarray(o, o + WIDTH[type])'],
  ['a free place written differently', 'l.active !== 0', '!(l.active === 0)'],
  ['the size of a position as a number', 'LEG_SIZE = sizeOf(LEG)', 'LEG_SIZE = 96'],
  ['a table that isn\'t used here', 'minShares: ["u64", 120]', 'minShares: ["u64", 128]'],
  ['the places by hand', 'sizeOf(PORTFOLIO) + place * LEG_SIZE', '136 + 96 * place'],
];
export const REFUSED: Case[] = [
  ['bytes from the other end', 'readUInt16LE', 'readUInt16BE'],
  ['a table that is changed', 'export const MAX_LEGS = 8;', '(MARKET as any).markPrice = ["u64", 288];\nexport const MAX_LEGS = 8;'],
  ['a table that is changed by a function', 'export const MAX_LEGS = 8;', 'Object.assign(MARKET, { markPrice: ["u64", 288] });\nexport const MAX_LEGS = 8;'],
  ['a table that others can change', 'activeLegs: ["u64", 352],', 'activeLegs: ["u64", 352] as [FieldType, number],'],
  ['a type without a case', 'case "u32": return data.readUInt32LE(o);', ''],
  ['a size that may be larger', 'data.length === size', 'data.length >= size'],
];
