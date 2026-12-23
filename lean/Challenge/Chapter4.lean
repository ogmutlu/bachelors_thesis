import Doors.Hypotheses

/-!
# Challenge: Chapter 4

Only statements, with `sorry` instead of proofs. This file imports the definitions of the problems and
none of the proofs. `lake comparator --config Challenge/chapter4.json` checks that `Doors.Statements`
proves exactly these statements.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Lemma 4.3: the majority of three satisfying assignments of a 2-SAT formula is satisfying. -/
theorem majority_satisfies {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {r s t : ℕ → Bool}
    (hr : φ.eval r = true) (hs : φ.eval s = true) (ht : φ.eval t = true) :
    φ.eval (fun x => maj (r x) (s x) (t x)) = true := by
  sorry

/-- Lemma 4.4: reachable assignments can be reached by flipping only variables that differ. -/
theorem reaches_flipping_differences {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {s t : ℕ → Bool}
    (hs : φ.eval s = true) (h : Relation.ReflTransGen (FlipStep φ) s t) :
    Relation.ReflTransGen (fun u v => FlipStep φ u v ∧ ∀ x, u x ≠ v x → s x ≠ t x) s t := by
  sorry

/-- Theorem 4.5: 2-SAT Reconfiguration is in P. -/
theorem twoSatReconfiguration_mem_P : TwoSatReconfiguration ∈ P encSatReconfiguration := by
  sorry

/-- Corollary 4.6: SquaredDoorReconfiguration is in P. -/
theorem squaredDoorReconfiguration_mem_P :
    SquaredDoorReconfiguration ∈ P encSquaredReconfiguration := by
  sorry

/-- Theorem 4.8: VariableFlip 2-SAT is in P. -/
theorem variableFlipTwoSat_mem_P : VariableFlipTwoSat ∈ P encVariableFlip := by
  sorry

/-- Corollary 4.9: SquaredDoorReplacement is in P. -/
theorem squaredDoorReplacement_mem_P : SquaredDoorReplacement ∈ P encSquaredReplacement := by
  sorry

/-- Remark 4.10: replacement is in P for any objects with two options, if interference can be checked in
polynomial time. -/
theorem twoOptionReplacement_mem_P {α : Type} (enc : α ↪ List Bool)
    (conflict : (α × Bool) × (α × Bool) → Bool)
    (h : ComputableInPolyTime conflict
      (encProd (encProd enc encBool) (encProd enc encBool)) encBool) :
    TwoOptionReplacement conflict ∈ P (encProd (encList enc) (encProd (encList encBool) encNat)) := by
  sorry

/-- Lemma 4.12: DoorReplacement is in PSPACE. -/
theorem doorReplacement_mem_PSPACE : DoorReplacement ∈ PSPACE encReplacement := by
  sorry

/-- Theorem 4.15: DoorReplacement is PSPACE-complete. -/
theorem doorReplacement_pspaceComplete : PSPACEComplete encReplacement DoorReplacement := by
  sorry

/-- Corollary 4.16: DoorReconfiguration is PSPACE-complete. -/
theorem doorReconfiguration_pspaceComplete :
    PSPACEComplete encReconfiguration DoorReconfiguration := by
  sorry

/-- Remark 4.17: DoorReplacement stays PSPACE-complete for horizontal and vertical thresholds of length
4. -/
theorem axisDoorReplacement_pspaceComplete :
    PSPACEComplete encReplacement (AxisDoorReplacement 4) := by
  sorry

end Doors
