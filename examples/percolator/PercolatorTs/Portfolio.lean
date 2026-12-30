import Percolator.Records

/-- A portfolio as `src/next/records.ts` has it: the header, and the places that are taken. -/
structure PercolatorTs.Portfolio extends Percolator.Rec.Portfolio where
  legs : List Percolator.Rec.Leg
