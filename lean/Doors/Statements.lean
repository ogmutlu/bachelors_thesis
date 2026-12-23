import Doors.Motion.NP
import Doors.Motion.SatReduction
import Doors.Hypotheses
import Doors.Squared.Theorems
import Doors.Tiles.Reduction
import Doors.Circular.Lemma412
import Doors.Tiles.MotionHard
import Doors.Real.Membership
import Doors.Real.Reduction
import Doors.Coloring.Reduction
import Doors.ETR.Reduction

/-!
# The theorems of the thesis

This file collects the results. Each docstring names the item of the thesis and every deviation from
it. The proofs are in other files. Only Theorem 6.7 depends on an unproved result, which is an
explicit hypothesis of the theorem.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Chapter 3 -/

/-- **Lemma 3.2.** -/
theorem doorPlacement_mem_NP : DoorPlacement ∈ NP (encList encThreshold) := doorPlacement_mem_NP'

/-- **Theorem 3.5.** The proof reduces from the drawn planar 3-SAT variant of the library instead
of Planar Monotone 3-SAT, so [BK10] is not assumed. The transport and clause gadgets are those of the
thesis; the split gadget is a different one. -/
theorem doorPlacement_npComplete : NPComplete (encList encThreshold) DoorPlacement :=
  Tiles.doorPlacement_npComplete'

/-- **Remark 3.6.** -/
theorem axisDoorPlacement_npComplete :
    NPComplete (encList encThreshold) (AxisDoorPlacement 2) := Tiles.axisDoorPlacement_npComplete'

/-- **Theorem 3.8.** -/
theorem squaredDoorPlacement_mem_P : SquaredDoorPlacement ∈ P (encList encThreshold) := squaredPlacement_mem_P

/-- **Remark 3.9.** Added assumption: interference can be decided in polynomial time. -/
theorem twoOptionPlacement_mem_P {α : Type} (enc : α ↪ List Bool)
    (conflict : (α × Bool) × (α × Bool) → Bool)
    (h : ComputableInPolyTime conflict
      (encProd (encProd enc encBool) (encProd enc encBool)) encBool) :
    TwoOptionPlacement conflict ∈ P (encList enc) := placement_mem_P h

/-! ### Chapter 4: squared doors and 2-SAT -/

/-- **Lemma 4.3.** -/
theorem majority_satisfies {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {r s t : ℕ → Bool}
    (hr : φ.eval r = true) (hs : φ.eval s = true) (ht : φ.eval t = true) :
    φ.eval (fun x => maj (r x) (s x) (t x)) = true := eval_maj hφ hr hs ht

/-- **Lemma 4.4.** If `t` can be reached from `s`, then by flipping only variables on which `s` and
`t` differ. -/
theorem reaches_flipping_differences {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {s t : ℕ → Bool}
    (hs : φ.eval s = true) (h : Relation.ReflTransGen (FlipStep φ) s t) :
    Relation.ReflTransGen (fun u v => FlipStep φ u v ∧ ∀ x, u x ≠ v x → s x ≠ t x) s t := Flips.differences hφ hs h

/-- **Theorem 4.5.** -/
theorem twoSatReconfiguration_mem_P : TwoSatReconfiguration ∈ P encSatReconfiguration := reconfiguration_mem_P

/-- **Corollary 4.6.** -/
theorem squaredDoorReconfiguration_mem_P :
    SquaredDoorReconfiguration ∈ P encSquaredReconfiguration := squaredReconfiguration_mem_P

/-- **Theorem 4.8.** The proof reduces to Theorem 4.5 instead of using the implication graph, which also
avoids the case that is missing in the thesis. -/
theorem variableFlipTwoSat_mem_P : VariableFlipTwoSat ∈ P encVariableFlip := variableFlip_mem_P

/-- **Corollary 4.9.** -/
theorem squaredDoorReplacement_mem_P : SquaredDoorReplacement ∈ P encSquaredReplacement := squaredReplacement_mem_P

/-- **Remark 4.10.** Added assumption: interference can be decided in polynomial time. -/
theorem twoOptionReplacement_mem_P {α : Type} (enc : α ↪ List Bool)
    (conflict : (α × Bool) × (α × Bool) → Bool)
    (h : ComputableInPolyTime conflict
      (encProd (encProd enc encBool) (encProd enc encBool)) encBool) :
    TwoOptionReplacement conflict ∈ P (encProd (encList enc) (encProd (encList encBool) encNat)) :=
  replacement_mem_P h

/-! ### Chapter 4: circular doors -/

/-- **Lemma 4.12.** -/
theorem doorReplacement_mem_PSPACE : DoorReplacement ∈ PSPACE encReplacement :=
  doorReplacement_mem_PSPACE'

/-- **Theorem 4.15.** The proof uses the repaired AND gadget, see `Doors.Gadgets.And`. Its
source, Theorem 4.14 on constraint logic, is proved in the library. -/
theorem doorReplacement_pspaceComplete : PSPACEComplete encReplacement DoorReplacement :=
  ⟨doorReplacement_mem_PSPACE', Tiles.doorReplacement_pspaceHard⟩

/-- **Corollary 4.16.** -/
theorem doorReconfiguration_pspaceComplete :
    PSPACEComplete encReconfiguration DoorReconfiguration :=
  ⟨doorReconfiguration_mem_PSPACE, Tiles.doorReconfiguration_pspaceHard⟩

/-- **Remark 4.17.** -/
theorem axisDoorReplacement_pspaceComplete :
    PSPACEComplete encReplacement (AxisDoorReplacement 4) :=
  ⟨axisDoorReplacement_mem_PSPACE 4, Tiles.axisDoorReplacement_pspaceHard⟩

/-! ### Chapter 5

The thesis reduces from Planar 3-Coloring with the gadgets of [DDHO03]. The proofs here reduce from
SAT with other gadgets, so they need neither that reduction nor its source. Theorem 5.4 and Lemmas
5.5 to 5.8, which belong to the reduction of the thesis, are therefore not formalized. -/

namespace Motion

/-- **Lemma 5.2.** -/
theorem pushOpenDoors_mem_NP : PushOpenDoors ∈ NP encFloor := pushOpenDoors_mem

/-- **Theorem 5.9**. The proof reduces from SAT, so it needs no assumption. -/
theorem pushOpenDoors_npComplete : NPComplete encFloor PushOpenDoors := ⟨pushOpenDoors_mem, pushOpenDoors_hard⟩

/-- **Remark 5.10**. -/
theorem pushOpenDoors_legal_npComplete : NPComplete encFloor {F | F ∈ PushOpenDoors ∧ F.LegalSquared} :=
  ⟨pushOpenDoors_legal_mem, pushOpenDoors_legal_hard⟩

/-- **Theorem 5.11**. -/
theorem pushPullOpenDoors_npComplete : NPComplete encFloor PushPullOpenDoors :=
  ⟨pushPullOpenDoors_mem, pushPullOpenDoors_hard⟩

/-- Section 5.2: Pull-Open-Doors is in NP. The thesis leaves its hardness open; see `Doors.Open.Statements`. -/
theorem pullOpenDoors_mem_NP : PullOpenDoors ∈ NP encFloor := pullOpenDoors_mem

/-- The source problem of the thesis for Theorem 5.9: Planar 3-Coloring is NP-hard [GJ79], here also
when a drawing is part of the input. Theorem 5.9 above does not use it. -/
theorem planarThreeColoring_npHard : NPHard encDrawnGraph DrawnPlanarThreeColoring :=
  Coloring.drawnPlanarThreeColoring_npHard

end Motion

/-! ### Chapter 6 -/

namespace Real

/-- **Lemma 6.4.** The proof uses separating lines, because the predicate `InteriorDisjoint` of
the thesis accepts two identical triangles. -/
theorem realTriangularDoorPlacement_mem_existsR :
    RealTriangularDoorPlacement ∈ ExistsR encInstance :=
  realTriangularDoorPlacement_mem_existsR'

/-- The source problem of the thesis for Theorem 6.7: Planar-ETR-INV* is `∃ℝ`-hard [LMM18], here also
with the drawing in the input. The proof reduces from ETR in two halves: arithmetic, which squeezes all
values into `[1/2, 2]`, and planar, which lays the constraints out on a grid. -/
theorem planarETRInv_existsRHard : ExistsRHard encDrawnETRInv DrawnPlanarETRInv :=
  ETR.drawnPlanarETRInv_existsRHard

/-- **Theorem 6.7.** The proof uses other gadgets than the thesis, because the one for `z ≥ x + y`
(Figure 6.5) is wrong as drawn. -/
theorem realTriangularDoorPlacement_existsRComplete :
    ExistsRComplete encInstance RealTriangularDoorPlacement :=
  ⟨realTriangularDoorPlacement_mem_existsR', realTriangularDoorPlacement_hard planarETRInv_existsRHard⟩

end Real

end Doors
