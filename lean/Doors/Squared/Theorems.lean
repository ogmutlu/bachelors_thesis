import Doors.Squared.Conflict
import Doors.TwoSat.TwoOption

/-!
# Squared doors: placement, replacement and reconfiguration are in P
(thesis, Theorem 3.8 and Corollaries 4.6 and 4.9)
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- For valid thresholds, legality of squared doors is expressed by the integer test. -/
theorem squaredLegal_iff {D : List Threshold} (hD : ValidThresholds D) (s : Fin D.length → Bool) :
    SquaredLegal D s ↔ TwoOptionLegal squareConflict D s := by
  refine forall₂_congr fun i j => imp_congr_right fun _ => ?_
  rw [← Bool.not_eq_true, squareConflict_iff (hD.1 _ (D.get_mem j))]
  rfl

theorem squaredLegal_eq {D : List Threshold} (hD : ValidThresholds D) :
    SquaredLegal D = TwoOptionLegal squareConflict D :=
  funext fun s => propext (squaredLegal_iff hD s)

/-! ### Polynomial time of the tests -/

@[fun_prop]
theorem computable_vecAlong : ComputableInPolyTime vecAlong encThreshold encIntPoint := by
  unfold vecAlong; polytime

@[fun_prop]
theorem computable_vecAcross : ComputableInPolyTime (fun x : Threshold × Bool => vecAcross x.1 x.2)
    (encProd encThreshold encBool) encIntPoint := by
  unfold vecAcross; polytime

@[fun_prop]
theorem computable_dot : ComputableInPolyTime (fun x : (ℤ × ℤ) × (ℤ × ℤ) => dot x.1 x.2)
    (encProd encIntPoint encIntPoint) encIntBin := by
  unfold dot; polytime

@[fun_prop]
theorem computable_offset : ComputableInPolyTime (fun x : Threshold × Threshold => offset x.1 x.2)
    (encProd encThreshold encThreshold) encIntPoint := by
  unfold offset; polytime

/-- Encoding of inequalities. -/
abbrev encIneq : Ineq ↪ List Bool := encProd encIntBin (encProd encIntBin encIntBin)

@[fun_prop]
theorem computable_between :
    ComputableInPolyTime (fun x : ((ℤ × ℤ) × ℤ) × ℤ => between x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encIntBin encIntBin) encIntBin) encIntBin) (encList encIneq) := by
  unfold between; polytime

theorem computable_squareSystem : ComputableInPolyTime squareSystem
    (encProd (encProd encThreshold encBool) (encProd encThreshold encBool)) (encList encIneq) := by
  have u1 : ComputableInPolyTime (fun x : (Threshold × Bool) × (Threshold × Bool) =>
      vecAlong x.1.1) (encProd (encProd encThreshold encBool) (encProd encThreshold encBool))
      encIntPoint := by fun_prop
  have w1 : ComputableInPolyTime (fun x : (Threshold × Bool) × (Threshold × Bool) =>
      vecAcross x.1.1 x.1.2) (encProd (encProd encThreshold encBool) (encProd encThreshold encBool))
      encIntPoint := by fun_prop
  have u2 : ComputableInPolyTime (fun x : (Threshold × Bool) × (Threshold × Bool) =>
      vecAlong x.2.1) (encProd (encProd encThreshold encBool) (encProd encThreshold encBool))
      encIntPoint := by fun_prop
  have w2 : ComputableInPolyTime (fun x : (Threshold × Bool) × (Threshold × Bool) =>
      vecAcross x.2.1 x.2.2) (encProd (encProd encThreshold encBool) (encProd encThreshold encBool))
      encIntPoint := by fun_prop
  have o : ComputableInPolyTime (fun x : (Threshold × Bool) × (Threshold × Bool) =>
      offset x.1.1 x.2.1) (encProd (encProd encThreshold encBool) (encProd encThreshold encBool))
      encIntPoint := by fun_prop
  have n := computable_dot.comp (u2.prod u2)
  have h1 := computable_between.comp
    ((((computable_dot.comp (u1.prod u2)).prod (computable_dot.comp (w1.prod u2))).prod
      (computable_dot.comp (o.prod u2))).prod n)
  have h2 := computable_between.comp
    ((((computable_dot.comp (u1.prod w2)).prod (computable_dot.comp (w1.prod w2))).prod
      (computable_dot.comp (o.prod w2))).prod n)
  have h12 := (ComputableInPolyTime.listAppend encIneq).comp (h1.prod h2)
  have h3 := (ComputableInPolyTime.listAppend encIneq).comp
    ((ComputableInPolyTime.const (between 0 1 0 1)).prod h12)
  exact (ComputableInPolyTime.listAppend encIneq).comp
    ((ComputableInPolyTime.const (between 1 0 0 1)).prod h3)

theorem computable_elimFst :
    ComputableInPolyTime elimFst (encList encIneq) (encList (encProd encIntBin encIntBin)) := by
  unfold elimFst; polytime

theorem computable_elimSnd :
    ComputableInPolyTime elimSnd (encList (encProd encIntBin encIntBin)) (encList encIntBin) := by
  unfold elimSnd; polytime

theorem computable_feasible : ComputableInPolyTime feasible (encList encIneq) encBool := by
  have h := computable_elimSnd.comp computable_elimFst
  have h' : ComputableInPolyTime (fun l : List ℤ => l.all fun r => decide (0 ≤ r))
      (encList encIntBin) encBool := by polytime
  exact h'.comp h

theorem computable_squareConflict : ComputableInPolyTime squareConflict
    (encProd (encProd encThreshold encBool) (encProd encThreshold encBool)) encBool :=
  computable_feasible.comp computable_squareSystem

/-- The test for valid thresholds. -/
def validBool (D : List Threshold) : Bool := (D.all fun d => !decide (d.a = d.b)) && decide D.Nodup

theorem validBool_iff {D : List Threshold} : validBool D = true ↔ ValidThresholds D := by
  simp [validBool, ValidThresholds]

theorem computable_validBool : ComputableInPolyTime validBool (encList encThreshold) encBool := by
  have h : ComputableInPolyTime (fun D : List Threshold => decide D.Nodup) (encList encThreshold)
      encBool := .decide_nodup .id'
  unfold validBool; polytime

/-! ### The theorems -/

/-- Theorem 3.8. -/
theorem squaredPlacement_mem_P : SquaredDoorPlacement ∈ P (encList encThreshold) := by
  obtain ⟨f, hf, hfs⟩ := mem_P.1 (placement_mem_P computable_squareConflict)
  have h := computable_validBool
  refine mem_P.2 ⟨fun D => validBool D && f D, by polytime, fun D => ?_⟩
  rw [Bool.and_eq_true, validBool_iff, ← hfs]
  exact and_congr_right fun hD => exists_congr fun s => squaredLegal_iff hD s

/-- Corollary 4.9. -/
theorem squaredReplacement_mem_P : SquaredDoorReplacement ∈ P encSquaredReplacement := by
  obtain ⟨f, hf, hfs⟩ := mem_P.1 (replacement_mem_P computable_squareConflict)
  have h1 := computable_validBool
  have h2 : ComputableInPolyTime (fun x : SquaredReplacementInstance =>
      (x.thresholds, x.sides, x.target)) encSquaredReplacement
      (encProd (encList encThreshold) (encProd (encList encBool) encNat)) := by polytime
  have h3 := hf.comp h2
  refine mem_P.2 ⟨fun x => validBool x.thresholds && f (x.thresholds, x.sides, x.target),
    by polytime, fun x => ?_⟩
  rw [Bool.and_eq_true, validBool_iff, ← hfs]
  refine and_congr_right fun hD => ?_
  rw [squaredLegal_eq hD]
  rfl

/-- Corollary 4.6. -/
theorem squaredReconfiguration_mem_P :
    SquaredDoorReconfiguration ∈ P encSquaredReconfiguration := by
  have h1 := computable_validBool
  have h2 := computable_toCNF computable_squareConflict
  have h3 := computable_truePositions
  have h4 : ComputableInPolyTime (fun x : SquaredReconfigurationInstance =>
      (⟨toCNF squareConflict x.thresholds, truePositions x.start, truePositions x.goal⟩ :
        SatReconfigurationInstance)) encSquaredReconfiguration encSatReconfiguration := by polytime
  have h5 := computable_decideReconfiguration.comp h4
  refine mem_P.2 ⟨fun x => (validBool x.thresholds &&
    (decide (x.start.length = x.thresholds.length) && decide (x.goal.length = x.thresholds.length)))
    && decideReconfiguration
      ⟨toCNF squareConflict x.thresholds, truePositions x.start, truePositions x.goal⟩,
    by polytime, fun x => ?_⟩
  simp only [Bool.and_eq_true, validBool_iff, decide_eq_true_eq, ← decideReconfiguration_iff,
    ← reconfiguration_iff, and_assoc]
  refine and_congr_right fun hD => ?_
  rw [squaredLegal_eq hD]

end Doors
