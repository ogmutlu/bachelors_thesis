import Doors.Hypotheses

/-!
# Challenge: Chapter 6

Only statements, with `sorry` instead of proofs. This file imports the definitions of the problems and
none of the proofs. `lake comparator --config Challenge/chapter6.json` checks that `Doors.Statements`
proves exactly these statements.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Real

/-- Lemma 6.4: RealTriangularDoorPlacement is in ∃ℝ. -/
theorem realTriangularDoorPlacement_mem_existsR :
    RealTriangularDoorPlacement ∈ ExistsR encInstance := by
  sorry

/-- The source problem that the thesis cites: Planar-ETR-INV* is ∃ℝ-hard, with the drawing in the input. -/
theorem planarETRInv_existsRHard : ExistsRHard encDrawnETRInv DrawnPlanarETRInv := by
  sorry

/-- Theorem 6.7: RealTriangularDoorPlacement is ∃ℝ-complete. -/
theorem realTriangularDoorPlacement_existsRComplete :
    ExistsRComplete encInstance RealTriangularDoorPlacement := by
  sorry

end Real

end Doors
