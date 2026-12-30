import Percolator.Records

/-- A portfolio as `src/next/records.ts` has it: the header, and the places that are taken. -/
structure PercolatorTs.Portfolio extends Percolator.Rec.Portfolio where
  legs : List Percolator.Rec.Leg

/-- A portfolio and its key, as `At<Portfolio>` in `src/next/keeper.ts` has them. -/
structure PercolatorTs.At where
  key : LeanSVM.Verify.Pubkey
  value : PercolatorTs.Portfolio

/-! What `src/next/records.ts` gives back. The keeper reads more of it than it uses: `place` is for closing by hand. -/

/-- A position, and its place in the portfolio (0 to 7). -/
structure PercolatorTs.PlacedLeg extends Percolator.Rec.Leg where
  place : Nat

/-- A portfolio, with the places that are taken. -/
structure PercolatorTs.ReadPortfolio extends Percolator.Rec.Portfolio where
  legs : List PercolatorTs.PlacedLeg
