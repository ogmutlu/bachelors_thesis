import Doors.Circular.PolyTime
import Doors.Circular.NP

/-!
# Membership of the placement problems in NP (thesis, Lemma 3.2 and the easy half of Remark 3.6)
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

@[fun_prop]
theorem computable_doorClauses :
    ComputableInPolyTime (fun x : (Threshold × ℕ) × (Threshold × ℕ) => doorClauses x.1 x.2)
      (encProd (encProd encThreshold encNat) (encProd encThreshold encNat)) encCNF := by
  have h0 : ComputableInPolyTime (fun _ : (Threshold × ℕ) × (Threshold × ℕ) => orientationPairs)
      (encProd (encProd encThreshold encNat) (encProd encThreshold encNat))
      (encList (encProd encOrientation encOrientation)) := .const _
  unfold doorClauses conflictClause encCNF
  exact .mapWithInput (.filterWithInput h0 (by polytime)) (by polytime)

/-- Positions in binary. -/
theorem computable_zipIdx : ComputableInPolyTime (fun D : List Threshold => D.zipIdx)
    (encList encThreshold) (encList (encProd encThreshold encNat)) :=
  .reencodeList (.zipIdx encThreshold) ((ComputableInPolyTime.fst _ _).prod
    (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))

theorem computable_doorCNF : ComputableInPolyTime doorCNF (encList encThreshold) encCNF := by
  have h1 : ComputableInPolyTime (fun x : List (Threshold × ℕ) × (Threshold × ℕ) =>
      x.1.flatMap fun q => doorClauses x.2 q)
      (encProd (encList (encProd encThreshold encNat)) (encProd encThreshold encNat)) encCNF := by
    have := computable_doorClauses
    unfold encCNF at this ⊢
    exact .flatMapWithInput (.fst _ _) (this.comp ((ComputableInPolyTime.snd _ _).comp
      (.fst _ _) |>.prod (.snd _ _)))
  have h2 : ComputableInPolyTime (fun D : List (Threshold × ℕ) =>
      D.flatMap fun p => D.flatMap fun q => doorClauses p q)
      (encList (encProd encThreshold encNat)) encCNF := by
    unfold encCNF at h1 ⊢
    exact .flatMapWithInput .id' h1
  exact h2.comp computable_zipIdx

/-- **Lemma 3.2.** -/
theorem doorPlacement_mem_NP' : DoorPlacement ∈ NP (encList encThreshold) := by
  refine PolyTimeReducible.mem_NP (B := SAT) (encB := encCNF)
    ⟨fun D => if validBool D = true then doorCNF D else [[]], ?_, fun D => ?_⟩ SAT.mem_NP
  · have h1 := computable_doorCNF
    have h2 := computable_validBool
    polytime
  · by_cases h : validBool D = true
    · simp only [h, ite_true]
      have hD := validBool_iff.1 h
      exact (and_iff_right hD).trans (doorCNF_satisfiable hD).symm
    · simp only [h]
      refine iff_of_false (fun h' => h (validBool_iff.2 h'.1)) ?_
      rintro ⟨s, hs⟩
      simp at hs

/-- The restriction to horizontal and vertical thresholds of a given length, as a test. -/
def axisBool (L : ℕ) (D : List Threshold) : Bool := D.all fun d =>
  (decide (d.a.2 = d.b.2) && (decide (d.b.1 = d.a.1 + L) || decide (d.a.1 = d.b.1 + L))) ||
    (decide (d.a.1 = d.b.1) && (decide (d.b.2 = d.a.2 + L) || decide (d.a.2 = d.b.2 + L)))

theorem axisBool_iff {L : ℕ} {D : List Threshold} :
    axisBool L D = true ↔ ∀ d ∈ D, d.IsAxisParallel L := by
  simp [axisBool, Threshold.IsAxisParallel]

theorem computable_axisBool (L : ℕ) :
    ComputableInPolyTime (axisBool L) (encList encThreshold) encBool := by
  unfold axisBool; polytime

theorem axisDoorPlacement_mem_NP (L : ℕ) : AxisDoorPlacement L ∈ NP (encList encThreshold) := by
  refine PolyTimeReducible.mem_NP (B := DoorPlacement) (encB := encList encThreshold)
    ⟨fun D => if axisBool L D = true then D else [⟨(0, 0), (0, 0)⟩], ?_, fun D => ?_⟩
    doorPlacement_mem_NP'
  · have h := computable_axisBool L
    polytime
  · by_cases h : axisBool L D = true
    · simp only [h, ite_true]
      exact and_iff_left (axisBool_iff.1 h)
    · simp only [h]
      refine iff_of_false (fun h' => h (axisBool_iff.2 h'.2)) fun h' => ?_
      exact h'.1.1 _ (List.mem_singleton_self _) rfl

end Doors
