import Doors.Circular.Conflict
import Doors.Problems

/-!
# DoorPlacement is in NP (thesis, Lemma 3.2)

Door `i` gets the variables `2 i` for its side and `2 i + 1` for its hinge. Every conflict between
two orientations of two doors becomes a clause with four literals.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- For valid thresholds, legality is expressed by the integer test. -/
theorem circularLegal_iff {D : List Threshold} (hD : ValidThresholds D) (p : Placement D) :
    Legal .circular D p ↔
      ∀ i j, i ≠ j → circleConflict ((D.get i, p i), (D.get j, p j)) = false := by
  refine forall₂_congr fun i j => imp_congr_right fun _ => ?_
  rw [← Bool.not_eq_true, circleConflict_iff (hD.1 _ (D.get_mem i)) (hD.1 _ (D.get_mem j))]

/-- The four orientations. -/
def orientations : List Orientation :=
  [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]

theorem mem_orientations (o : Orientation) : o ∈ orientations := by
  obtain ⟨a, b⟩ := o; cases a <;> cases b <;> decide

/-- All pairs of orientations. -/
def orientationPairs : List (Orientation × Orientation) := orientations.product orientations

theorem mem_orientationPairs (o : Orientation × Orientation) : o ∈ orientationPairs :=
  List.mem_product.2 ⟨mem_orientations _, mem_orientations _⟩

/-- The clause that forbids two orientations of the doors `i` and `j`. -/
def conflictClause (i j : ℕ) (o : Orientation × Orientation) : Clause ℕ :=
  [(2 * i, !o.1.side), (2 * i + 1, !o.1.hinge), (2 * j, !o.2.side), (2 * j + 1, !o.2.hinge)]

/-- The clauses for two doors with their positions. -/
def doorClauses (p q : Threshold × ℕ) : CNF ℕ :=
  (orientationPairs.filter fun o =>
    !decide (p.2 = q.2) && circleConflict ((p.1, o.1), (q.1, o.2))).map (conflictClause p.2 q.2)

/-- The formula of a set of thresholds. -/
def doorCNF (D : List Threshold) : CNF ℕ :=
  D.zipIdx.flatMap fun p => D.zipIdx.flatMap fun q => doorClauses p q

theorem mem_doorCNF {D : List Threshold} {c : Clause ℕ} : c ∈ doorCNF D ↔
    ∃ (i j : Fin D.length) (o : Orientation × Orientation), i ≠ j ∧
      circleConflict ((D.get i, o.1), (D.get j, o.2)) = true ∧ c = conflictClause i j o := by
  simp only [doorCNF, doorClauses, List.mem_map, List.mem_flatMap, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Prod.exists,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨x, i, ⟨hi, hx⟩, y, j, ⟨hj, hy⟩, a, b, ⟨-, hij, h⟩, hc⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, a, b, by simpa using hij, by simpa [hx, hy] using h, hc.symm⟩
  · rintro ⟨i, j, a, b, hij, h, rfl⟩
    exact ⟨_, i, ⟨i.2, rfl⟩, _, j, ⟨j.2, rfl⟩, a, b,
      ⟨mem_orientationPairs _, fun e => hij (Fin.ext e), h⟩, rfl⟩

/-- The placement given by an assignment. -/
def assigned (D : List Threshold) (s : ℕ → Bool) : Placement D :=
  fun i => ⟨s (2 * i), s (2 * i + 1)⟩

theorem eval_doorCNF {D : List Threshold} {s : ℕ → Bool} : (doorCNF D).eval s = true ↔
    ∀ i j, i ≠ j → circleConflict ((D.get i, assigned D s i), (D.get j, assigned D s j)) = false := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i j hij
    by_contra hc
    have := h _ (mem_doorCNF.2 ⟨i, j, (_, _), hij, by simpa using hc, rfl⟩)
    simp [assigned, conflictClause] at this
  · intro h c hc
    obtain ⟨i, j, ⟨o, o'⟩, hij, hcf, rfl⟩ := mem_doorCNF.1 hc
    have hl := h i j hij
    by_contra hn
    simp only [conflictClause, Clause.eval_cons, Bool.or_eq_true, not_or] at hn
    have e1 : assigned D s i = o := by
      obtain ⟨a, b⟩ := o
      have h1 := hn.1; have h2 := hn.2.1
      simp only [Literal.eval] at h1 h2
      simp only [assigned, Orientation.mk.injEq]
      revert h1 h2
      cases s (2 * i) <;> cases s (2 * i + 1) <;> cases a <;> cases b <;> simp
    have e2 : assigned D s j = o' := by
      obtain ⟨a, b⟩ := o'
      have h1 := hn.2.2.1; have h2 := hn.2.2.2.1
      simp only [Literal.eval] at h1 h2
      simp only [assigned, Orientation.mk.injEq]
      revert h1 h2
      cases s (2 * j) <;> cases s (2 * j + 1) <;> cases a <;> cases b <;> simp
    rw [e1, e2, hcf] at hl
    exact absurd hl (by simp)

theorem doorCNF_satisfiable {D : List Threshold} (hD : ValidThresholds D) :
    (∃ s, (doorCNF D).eval s = true) ↔ ∃ p : Placement D, Legal .circular D p := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, (circularLegal_iff hD _).2 (eval_doorCNF.1 hs)⟩
  · rintro ⟨p, hp⟩
    let s : ℕ → Bool := fun n => if h : n / 2 < D.length then
      (if n % 2 = 0 then (p ⟨n / 2, h⟩).side else (p ⟨n / 2, h⟩).hinge) else false
    have hs : assigned D s = p := by
      funext i
      have h1 : 2 * (i : ℕ) / 2 = i := by omega
      have h2 : (2 * (i : ℕ) + 1) / 2 = i := by omega
      have h3 : (2 * (i : ℕ) + 1) % 2 ≠ 0 := by omega
      simp [assigned, s, h1, h2]
    exact ⟨s, eval_doorCNF.2 (hs ▸ (circularLegal_iff hD p).1 hp)⟩

end Doors
