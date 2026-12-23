import Doors.Real.Lemma64
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Axis-parallel triangles

Isosceles right triangles with horizontal and vertical catheti. The interiors of two of them are
disjoint if and only if one of the eight directions `D8` separates them.
-/

namespace Doors.Real

/-- The eight directions. -/
def D8 : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]

/-- The triangle with the right angle at `(x, y)` and the signed catheti `lx` and `ly`. -/
def axisCorners (x y : ℝ) (l : ℤ × ℤ) : Plane × Plane × Plane := ((x, y), (x + l.1, y), (x, y + l.2))

/-- The catheti are equally long. -/
def Legs (l : ℤ × ℤ) : Prop := l.1 ≠ 0 ∧ (l.2 = l.1 ∨ l.2 = -l.1)

instance (l : ℤ × ℤ) : Decidable (Legs l) := inferInstanceAs (Decidable (_ ∧ _))

/-- The largest value of the direction `d` on a triangle, relative to its right angle. -/
def hi (d l : ℤ × ℤ) : ℤ := max 0 (max (d.1 * l.1) (d.2 * l.2))

/-- The smallest value of the direction `d` on a triangle, relative to its right angle. -/
def lo (d l : ℤ × ℤ) : ℤ := min 0 (min (d.1 * l.1) (d.2 * l.2))

/-- The direction `d` separates two triangles. -/
def SepDir (d : ℤ × ℤ) (x y : ℝ) (l : ℤ × ℤ) (x' y' : ℝ) (l' : ℤ × ℤ) : Prop :=
  d.1 * x + d.2 * y + hi d l ≤ d.1 * x' + d.2 * y' + lo d l'

theorem Legs.exists {l : ℤ × ℤ} (h : Legs l) : ∃ w : ℤ, 0 < w ∧ ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧
    (t = 1 ∨ t = -1) ∧ l = (s * w, t * w) := by
  obtain ⟨a, b⟩ := l
  obtain ⟨h0, h1⟩ := h
  simp only at h0 h1
  rcases lt_or_gt_of_ne h0 with h | h <;> rcases h1 with h1 | h1
  · exact ⟨-a, by omega, -1, -1, by simp, by simp, by simp [h1]⟩
  · exact ⟨-a, by omega, -1, 1, by simp, by simp, by simp [h1]⟩
  · exact ⟨a, by omega, 1, 1, by simp, by simp, by simp [h1]⟩
  · exact ⟨a, by omega, 1, -1, by simp, by simp, by simp [h1]⟩

theorem Legs.rightIsosceles {l : ℤ × ℤ} (h : Legs l) (x y : ℝ) : RightIsosceles (axisCorners x y l) := by
  obtain ⟨w, hw, s, t, hs, ht, rfl⟩ := h.exists
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have : (0 : ℝ) < (w : ℝ) ^ 2 := by positivity
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp [axisCorners] <;> nlinarith

/-- The open triangle lies in the interior. -/
theorem mem_interior_axis {x y u v : ℝ} {w s t : ℤ} (hw : 0 < w) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (h1 : 0 < s * (u - x)) (h2 : 0 < t * (v - y))
    (h3 : s * (u - x) + t * (v - y) < w) : ((u, v) : Plane) ∈ interior (tri (axisCorners x y (s * w, t * w))) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [mem_interior]
  refine ⟨{p | 0 < s * (p.1 - x) ∧ 0 < t * (p.2 - y) ∧ s * (p.1 - x) + t * (p.2 - y) < w}, ?_, ?_, h1, h2, h3⟩
  · rintro ⟨a, b⟩ ⟨g1, g2, g3⟩
    simp only at g1 g2 g3
    have hs' : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have ht' : (t : ℝ) * t = 1 := by rcases ht with rfl | rfl <;> norm_num
    have key := (convex_convexHull ℝ ({(axisCorners x y (s * w, t * w)).1, (axisCorners x y (s * w, t * w)).2.1,
      (axisCorners x y (s * w, t * w)).2.2} : Set Plane)).sum_mem (t := Finset.univ)
      (w := ![1 - s * (a - x) / w - t * (b - y) / w, s * (a - x) / w, t * (b - y) / w])
      (z := ![(axisCorners x y (s * w, t * w)).1, (axisCorners x y (s * w, t * w)).2.1,
        (axisCorners x y (s * w, t * w)).2.2]) ?_ ?_ ?_
    · refine Set.mem_of_eq_of_mem ?_ key
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, axisCorners,
        Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      push_cast
      ext
      · field_simp
        linear_combination (-(a - x) * w) * hs'
      · field_simp
        linear_combination (-(b - y) * w) * ht'
    · intro i _
      fin_cases i
      · have : s * (a - x) / w + t * (b - y) / w ≤ 1 := by
          rw [← add_div, div_le_one hw']
          exact g3.le
        simp
        linarith
      · exact div_nonneg g1.le hw'.le
      · exact div_nonneg g2.le hw'.le
    · simp [Fin.sum_univ_three]
      ring
    · intro i _
      apply subset_convexHull
      fin_cases i <;> simp
  · have c1 : Continuous fun p : Plane => (s : ℝ) * (p.1 - x) := by fun_prop
    have c2 : Continuous fun p : Plane => (t : ℝ) * (p.2 - y) := by fun_prop
    have c3 : Continuous fun p : Plane => (s : ℝ) * (p.1 - x) + t * (p.2 - y) := by fun_prop
    exact (isOpen_lt (continuous_const (y := (0 : ℝ))) c1).inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) c2).inter
        (isOpen_lt c3 (continuous_const (y := (w : ℝ)))))

/-- The main case: the first triangle points to the right and up. -/
theorem exists_common {x y x' y' w w' s t : ℝ} (hw : 0 < w) (hw' : 0 < w') (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1)
    (h : ∀ d ∈ D8, d.1 * x' + d.2 * y' + min 0 (min (d.1 * (s * w')) (d.2 * (t * w'))) <
      d.1 * x + d.2 * y + max 0 (max (d.1 * w) (d.2 * w))) :
    ∃ u v : ℝ, (x < u ∧ y < v ∧ u + v < x + y + w) ∧
      0 < s * (u - x') ∧ 0 < t * (v - y') ∧ s * (u - x') + t * (v - y') < w' := by
  have a1 : -w ≤ w := by linarith
  have a2 : -w ≤ 0 := by linarith
  have b1 : -w' ≤ w' := by linarith
  have b2 : -w' ≤ 0 := by linarith
  simp only [D8, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp [a1, a2, b1, b2, hw.le, hw'.le] at h1 h2 h3 h4 h5 h6 h7 h8
  · obtain ⟨u, hu, hu'⟩ := Order.exists_between_finsets {x, x'}
      {x + y + w - y, x + y + w - y', x' + y' + w' - y, x' + y' + w' - y'} (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hu hu'
    obtain ⟨v, hv, hv'⟩ := Order.exists_between_finsets {y, y'} {x + y + w - u, x' + y' + w' - u} (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hv hv'
    exact ⟨u, v, ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · -- `u > x'`, `v < y'`, `v > y' - w' + u - x'`
    obtain ⟨u, hu, hu'⟩ := Order.exists_between_finsets {x, x'}
      {x + w, x' + w', (x + y + w - y' + w' + x') / 2} (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hu hu'
    obtain ⟨v, hv, hv'⟩ := Order.exists_between_finsets {y, y' - w' + u - x'} {x + y + w - u, y'} (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hv hv'
    exact ⟨u, v, ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · -- `u < x'`, `v > y'`, `v < y' + w' + u - x'`
    obtain ⟨u, hu, hu'⟩ := Order.exists_between_finsets {x, x' - w', y - y' - w' + x'}
      {x', x + w, x + y + w - y'} (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hu hu'
    obtain ⟨v, hv, hv'⟩ := Order.exists_between_finsets {y, y'} {x + y + w - u, y' + w' + u - x'} (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hv hv'
    exact ⟨u, v, ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · -- `u < x'`, `v < y'`, `v > y' - w' - u + x'`
    obtain ⟨u, hu, hu'⟩ := Order.exists_between_finsets {x, x' - w'} {x', x + w} (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hu hu'
    obtain ⟨v, hv, hv'⟩ := Order.exists_between_finsets {y, y' - w' - u + x'} {x + y + w - u, y'} (by
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hv hv'
    exact ⟨u, v, ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

/-- **Eight directions suffice.** -/
theorem exists_sepDir {x y x' y' : ℝ} {l l' : ℤ × ℤ} (hl : Legs l) (hl' : Legs l')
    (h : Disjoint (interior (tri (axisCorners x y l))) (interior (tri (axisCorners x' y' l')))) :
    ∃ d ∈ D8, SepDir d x y l x' y' l' := by
  by_contra hc
  push Not at hc
  obtain ⟨w, hw, s, t, hs, ht, rfl⟩ := hl.exists
  obtain ⟨w', hw', s', t', hs', ht', rfl⟩ := hl'.exists
  have r : (0 : ℝ) < w := by exact_mod_cast hw
  have r' : (0 : ℝ) < w' := by exact_mod_cast hw'
  have ss : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have tt : (t : ℝ) * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨u, v, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := exists_common (x := s * x) (y := t * y) (x' := s * x') (y' := t * y')
    (s := s * s') (t := t * t') r r' (by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp)
    (by rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp) (fun d hd => by
      have hd' : (s * d.1, t * d.2) ∈ D8 := by
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> revert d <;> decide
      have := lt_of_not_ge (hc _ hd')
      have e1 : ((s * d.1 * (s * w) : ℤ) : ℝ) = d.1 * w := by push_cast; linear_combination (d.1 * w : ℝ) * ss
      have e2 : ((t * d.2 * (t * w) : ℤ) : ℝ) = d.2 * w := by push_cast; linear_combination (d.2 * w : ℝ) * tt
      simp only [hi, lo, Int.cast_max, Int.cast_min, Int.cast_zero, e1, e2] at this
      push_cast at this
      have e3 : (d.1 : ℝ) * (s * s' * w') = s * d.1 * (s' * w') := by ring
      have e4 : (d.2 : ℝ) * (t * t' * w') = t * d.2 * (t' * w') := by ring
      rw [e3, e4]
      linarith)
  refine (Set.disjoint_left.1 h : ∀ ⦃a : Plane⦄, _ → a ∉ _) (a := ((s * u, t * v) : Plane))
    (mem_interior_axis hw hs ht ?_ ?_ ?_) (mem_interior_axis hw' hs' ht' ?_ ?_ ?_)
  · have : (s : ℝ) * (s * u - x) = u - s * x := by linear_combination u * ss
    rw [this]; linarith
  · have : (t : ℝ) * (t * v - y) = v - t * y := by linear_combination v * tt
    rw [this]; linarith
  · have e1 : (s : ℝ) * (s * u - x) = u - s * x := by linear_combination u * ss
    have e2 : (t : ℝ) * (t * v - y) = v - t * y := by linear_combination v * tt
    rw [e1, e2]; linarith
  · have : (s' : ℝ) * (s * u - x') = s * s' * (u - s * x') := by linear_combination (s' * x' : ℝ) * ss
    rw [this]; exact h4
  · have : (t' : ℝ) * (t * v - y') = t * t' * (v - t * y') := by linear_combination (t' * y' : ℝ) * tt
    rw [this]; exact h5
  · have e1 : (s' : ℝ) * (s * u - x') = s * s' * (u - s * x') := by linear_combination (s' * x' : ℝ) * ss
    have e2 : (t' : ℝ) * (t * v - y') = t * t' * (v - t * y') := by linear_combination (t' * y' : ℝ) * tt
    rw [e1, e2]; exact h6

theorem le_hi (d l : ℤ × ℤ) : 0 ≤ hi d l ∧ d.1 * l.1 ≤ hi d l ∧ d.2 * l.2 ≤ hi d l := by
  unfold hi; omega

theorem lo_le (d l : ℤ × ℤ) : lo d l ≤ 0 ∧ lo d l ≤ d.1 * l.1 ∧ lo d l ≤ d.2 * l.2 := by
  unfold lo; omega

/-- A separating direction gives a separating line. -/
theorem SepDir.separated {d : ℤ × ℤ} (hd : d ∈ D8) {x y x' y' : ℝ} {l l' : ℤ × ℤ} (h : SepDir d x y l x' y' l') :
    Separated (axisCorners x y l) (axisCorners x' y' l') := by
  have hd' : (1 : ℝ) ≤ (-d.1 : ℝ) ^ 2 + (-d.2) ^ 2 := by
    have : ∀ d ∈ D8, 1 ≤ (-d.1) ^ 2 + (-d.2) ^ 2 := by decide
    have := this d hd
    exact_mod_cast this
  obtain ⟨a1, a2, a3⟩ := le_hi d l
  obtain ⟨b1, b2, b3⟩ := lo_le d l'
  have a1' : (0 : ℝ) ≤ hi d l := by exact_mod_cast a1
  have a2' : (d.1 * l.1 : ℝ) ≤ hi d l := by exact_mod_cast a2
  have a3' : (d.2 * l.2 : ℝ) ≤ hi d l := by exact_mod_cast a3
  have b1' : (lo d l' : ℝ) ≤ 0 := by exact_mod_cast b1
  have b2' : (lo d l' : ℝ) ≤ d.1 * l'.1 := by exact_mod_cast b2
  have b3' : (lo d l' : ℝ) ≤ d.2 * l'.2 := by exact_mod_cast b3
  unfold SepDir at h
  refine ⟨-d.1, -d.2, -(d.1 * x + d.2 * y + hi d l), hd', ?_, ?_⟩
  · simp only [axisCorners, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · simp only [axisCorners, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> linarith

end Doors.Real
