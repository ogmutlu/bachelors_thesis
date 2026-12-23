import Doors.Hypotheses

/-!
# Challenge: Chapter 3

Only statements, with `sorry` instead of proofs. This file imports the definitions of the problems and
none of the proofs. `lake comparator --config Challenge/chapter3.json` checks that `Doors.Statements`
proves exactly these statements.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Lemma 3.2: DoorPlacement is in NP. -/
theorem doorPlacement_mem_NP : DoorPlacement ∈ NP (encList encThreshold) := by
  sorry

/-- Theorem 3.5: DoorPlacement is NP-complete. -/
theorem doorPlacement_npComplete : NPComplete (encList encThreshold) DoorPlacement := by
  sorry

/-- Remark 3.6: the same for horizontal and vertical thresholds of length 2. -/
theorem axisDoorPlacement_npComplete :
    NPComplete (encList encThreshold) (AxisDoorPlacement 2) := by
  sorry

/-- Theorem 3.8: SquaredDoorPlacement is in P. -/
theorem squaredDoorPlacement_mem_P : SquaredDoorPlacement ∈ P (encList encThreshold) := by
  sorry

/-- Remark 3.9: placement is in P for any objects with two options, if interference can be checked in
polynomial time. -/
theorem twoOptionPlacement_mem_P {α : Type} (enc : α ↪ List Bool)
    (conflict : (α × Bool) × (α × Bool) → Bool)
    (h : ComputableInPolyTime conflict
      (encProd (encProd enc encBool) (encProd enc encBool)) encBool) :
    TwoOptionPlacement conflict ∈ P (encList enc) := by
  sorry

end Doors
