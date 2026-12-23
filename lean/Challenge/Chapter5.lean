import Doors.Hypotheses

/-!
# Challenge: Chapter 5

Only statements, with `sorry` instead of proofs. This file imports the definitions of the problems and
none of the proofs. `lake comparator --config Challenge/chapter5.json` checks that `Doors.Statements`
proves exactly these statements.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Motion

/-- Lemma 5.2: Push-Open-Doors is in NP. -/
theorem pushOpenDoors_mem_NP : PushOpenDoors ∈ NP encFloor := by
  sorry

/-- Theorem 5.9: Push-Open-Doors is NP-complete. -/
theorem pushOpenDoors_npComplete : NPComplete encFloor PushOpenDoors := by
  sorry

/-- Remark 5.10: the same for legal placements of squared doors. -/
theorem pushOpenDoors_legal_npComplete : NPComplete encFloor {F | F ∈ PushOpenDoors ∧ F.LegalSquared} := by
  sorry

/-- Theorem 5.11: Push/Pull-Open-Doors is NP-complete. -/
theorem pushPullOpenDoors_npComplete : NPComplete encFloor PushPullOpenDoors := by
  sorry

/-- Section 5.2: Pull-Open-Doors is in NP. -/
theorem pullOpenDoors_mem_NP : PullOpenDoors ∈ NP encFloor := by
  sorry

/-- The source problem that the thesis cites: Planar 3-Coloring is NP-hard, with the drawing in the input. -/
theorem planarThreeColoring_npHard : NPHard encDrawnGraph DrawnPlanarThreeColoring := by
  sorry

end Motion

end Doors
