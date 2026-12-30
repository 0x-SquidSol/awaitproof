// Only so that TypeScript knows the types: what `src/next` uses from @solana/web3.js. None of it is translated.
export class PublicKey { constructor(value: unknown); toBase58(): string; equals(other: PublicKey): boolean; toBuffer(): Buffer; static findProgramAddressSync(seeds: Uint8Array[], program: PublicKey): [PublicKey, number]; }
export interface AccountMeta { pubkey: PublicKey; isSigner: boolean; isWritable: boolean }
export class TransactionInstruction { constructor(o: { programId: PublicKey; keys: AccountMeta[]; data?: Buffer }); }
export class SystemProgram { static programId: PublicKey; }
