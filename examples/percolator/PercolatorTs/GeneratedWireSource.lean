import Awaitproof.Source
/-!
src/next/wire.ts, percolator-cli at 5a4afcd5a6e47d8caf303e1f781306943dab4779 (Apache-2.0): its syntax, as Node has it without the types.
Made by awaitproof. Don't change it by hand.
-/

def Wire.source : Awaitproof.Source.File where
  imports := [⟨"AccountMeta", "@solana/web3.js", "AccountMeta"⟩, ⟨"PublicKey", "@solana/web3.js", "PublicKey"⟩, ⟨"TransactionInstruction", "@solana/web3.js", "TransactionInstruction"⟩]
  exports := [("TOKEN_PROGRAM", "TOKEN_PROGRAM"), ("U64_MAX", "U64_MAX"), ("read", "read"), ("write", "write"), ("signs", "signs"), ("u8", "u8"), ("u64", "u64"), ("call", "call"), ("addressOf", "addressOf")]
  body := [
    .const "TOKEN_PROGRAM" (.new_ "PublicKey" [.one (.str "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")]),
    .const "U64_MAX" (.op "-" (.op "<<" (.big 1) (.big 64)) (.big 1)),
    .const "read" (.fn [.mk (.name "pubkey") none] [.ret (some (.obj [.field "pubkey" (.var "pubkey"), .field "isSigner" (.bool false), .field "isWritable" (.bool false)]))]),
    .const "write" (.fn [.mk (.name "pubkey") none] [.ret (some (.obj [.field "pubkey" (.var "pubkey"), .field "isSigner" (.bool false), .field "isWritable" (.bool true)]))]),
    .const "signs" (.fn [.mk (.name "m") none] [.ret (some (.obj [.spread (.var "m"), .field "isSigner" (.bool true)]))]),
    .const "u8" (.fn [.mk (.name "n") none] [.ret (some (.method (.var "Buffer") "from" [.one (.list [.one (.var "n")])]))]),
    .func "u64" [.mk (.name "n") none] [.const (.name "b") (.method (.var "Buffer") "alloc" [.one (.num 8)]), .exp (.method (.var "b") "writeBigUInt64LE" [.one (.var "n")]), .ret (some (.var "b"))],
    .const "call" (.fn [] [.other "(programId , keys , ...data ) => new TransactionInstruction("]),
    .const "addressOf" (.fn [] [.other "(program , ...seeds ) => PublicKey.findProgramAddressSync(se"])]
