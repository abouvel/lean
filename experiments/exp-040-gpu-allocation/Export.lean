import Research.Projects.GPURollout

open Lean Research.GPU

private def counts (g : Triple) : List Nat := [g.A, g.B, g.C]

/-- Each row comes from the same Lean functions used by the proofs. -/
def main : IO Unit := do
  let w := exampleWeights
  let incumbent := largestRemainder w 4
  let rows := (List.range 13).map fun k =>
    let n := 4 + k
    Json.mkObj [("capacity", toJson n), ("old", toJson (counts (largestRemainder w n))),
      ("fixed", toJson (counts (growPool w incumbent k))),
      ("remainders", toJson (counts (quotaRemainders w n)))]
  IO.println (Json.mkObj [("weights", toJson (counts w)), ("rows", toJson rows)]).compress
