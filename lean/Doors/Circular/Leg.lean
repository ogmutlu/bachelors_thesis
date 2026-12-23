import Mathlib

/-!
# A segment and a quarter disk: the one-variable problem

A leg of a circular door is a segment. Along the segment, membership in another circular door means
two linear inequalities and one convex quadratic inequality in the parameter `t ∈ [0, 1]`. If there
is a solution at all, then one of at most five rational numbers is a solution: the vertex of the
parabola, the ends of the interval, or a zero of a linear function. So an integer test decides it.
-/

namespace Doors

/-- The coefficients of `0 ≤ a₁ + b₁ t`, `0 ≤ a₂ + b₂ t` and `A t² + 2 B t + C ≤ 0`. -/
abbrev LegData := (ℤ × ℤ) × (ℤ × ℤ) × ℤ × ℤ × ℤ

/-- The fraction `n / m` satisfies all constraints. -/
def legHolds (c : LegData) (q : ℤ × ℤ) : Bool :=
  decide (0 ≤ q.1) && decide (q.1 ≤ q.2) && decide (0 ≤ c.1.1 * q.2 + c.1.2 * q.1) &&
    decide (0 ≤ c.2.1.1 * q.2 + c.2.1.2 * q.1) &&
    decide (c.2.2.1 * (q.1 * q.1) + 2 * c.2.2.2.1 * (q.1 * q.2) + c.2.2.2.2 * (q.2 * q.2) ≤ 0)

/-- The zero of `a + b t` as a fraction with positive denominator, if there is one. -/
def crossing (l : ℤ × ℤ) : List (ℤ × ℤ) :=
  if 0 < l.2 then [(-l.1, l.2)] else if l.2 < 0 then [(l.1, -l.2)] else []

/-- The rational numbers that have to be tried. -/
def legCandidates (c : LegData) : List (ℤ × ℤ) :=
  [(-c.2.2.2.1, c.2.2.1), (0, 1), (1, 1)] ++ (crossing c.1 ++ crossing c.2.1)

/-- The integer test. -/
def legTest (c : LegData) : Bool := (legCandidates c).any (legHolds c)

theorem mem_crossing {l q : ℤ × ℤ} (h : q ∈ crossing l) : 0 < q.2 := by
  unfold crossing at h
  split_ifs at h with h1 h2 <;> simp at h <;> subst h <;> simp <;> omega

theorem crossing_val {l : ℤ × ℤ} (h : l.2 ≠ 0) :
    ∃ q ∈ crossing l, (q.1 : ℝ) / q.2 = -(l.1 : ℝ) / l.2 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨(l.1, -l.2), by simp [crossing, h, not_lt.2 h.le], by push_cast; rw [div_neg, neg_div]⟩
  · exact ⟨(-l.1, l.2), by simp [crossing, h], by push_cast; rfl⟩

theorem legHolds_iff {c : LegData} {q : ℤ × ℤ} (hq : 0 < q.2) :
    legHolds c q = true ↔ (0 ≤ (q.1 / q.2 : ℝ) ∧ (q.1 / q.2 : ℝ) ≤ 1) ∧
      0 ≤ (c.1.1 : ℝ) + c.1.2 * (q.1 / q.2) ∧ 0 ≤ (c.2.1.1 : ℝ) + c.2.1.2 * (q.1 / q.2) ∧
      (c.2.2.1 : ℝ) * (q.1 / q.2) ^ 2 + 2 * c.2.2.2.1 * (q.1 / q.2) + c.2.2.2.2 ≤ 0 := by
  have hq' : (0 : ℝ) < q.2 := by exact_mod_cast hq
  have lin (a b : ℤ) : (0 ≤ a * q.2 + b * q.1) ↔ 0 ≤ (a : ℝ) + b * (q.1 / q.2) := by
    have : (a : ℝ) + b * (q.1 / q.2) = ((a * q.2 + b * q.1 : ℤ) : ℝ) / q.2 := by
      push_cast; field_simp
    rw [this, le_div_iff₀ hq', zero_mul]; norm_cast
  have quad : (c.2.2.1 * (q.1 * q.1) + 2 * c.2.2.2.1 * (q.1 * q.2) + c.2.2.2.2 * (q.2 * q.2) ≤ 0) ↔
      (c.2.2.1 : ℝ) * (q.1 / q.2) ^ 2 + 2 * c.2.2.2.1 * (q.1 / q.2) + c.2.2.2.2 ≤ 0 := by
    have : (c.2.2.1 : ℝ) * (q.1 / q.2) ^ 2 + 2 * c.2.2.2.1 * (q.1 / q.2) + c.2.2.2.2 =
        ((c.2.2.1 * (q.1 * q.1) + 2 * c.2.2.2.1 * (q.1 * q.2) + c.2.2.2.2 * (q.2 * q.2) : ℤ) : ℝ) /
          (q.2 : ℝ) ^ 2 := by push_cast; field_simp
    rw [this, div_le_iff₀ (by positivity), zero_mul]; norm_cast
  have h0 : (0 ≤ (q.1 / q.2 : ℝ)) ↔ 0 ≤ q.1 := by
    rw [le_div_iff₀ hq', zero_mul]; norm_cast
  have h1 : ((q.1 / q.2 : ℝ) ≤ 1) ↔ q.1 ≤ q.2 := by rw [div_le_one hq']; norm_cast
  simp only [legHolds, Bool.and_eq_true, decide_eq_true_eq, h0, h1, ← lin, ← quad, and_assoc]

theorem legCandidates_pos {c : LegData} (hA : 0 < c.2.2.1) {q : ℤ × ℤ} (h : q ∈ legCandidates c) :
    0 < q.2 := by
  simp only [legCandidates, List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at h
  rcases h with rfl | rfl | rfl | h | h
  · exact hA
  · simp
  · simp
  · exact mem_crossing h
  · exact mem_crossing h

/-- The test decides whether the constraints have a real solution. -/
theorem legTest_iff {c : LegData} (hA : 0 < c.2.2.1) :
    legTest c = true ↔ ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ 0 ≤ (c.1.1 : ℝ) + c.1.2 * t ∧
      0 ≤ (c.2.1.1 : ℝ) + c.2.1.2 * t ∧
      (c.2.2.1 : ℝ) * t ^ 2 + 2 * c.2.2.2.1 * t + c.2.2.2.2 ≤ 0 := by
  rw [legTest, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨_, (legHolds_iff (legCandidates_pos hA hq)).1 h⟩
  rintro ⟨t, ⟨h0, h1⟩, hl1, hl2, hquad⟩
  have hA' : (0 : ℝ) < c.2.2.1 := by exact_mod_cast hA
  let val : ℤ × ℤ → ℝ := fun q => q.1 / q.2
  let F := (legCandidates c).toFinset
  have memF {q} : q ∈ F ↔ q ∈ legCandidates c := List.mem_toFinset
  have mτ : (-c.2.2.2.1, c.2.2.1) ∈ F := memF.2 (by simp [legCandidates])
  have m0 : ((0, 1) : ℤ × ℤ) ∈ F := memF.2 (by simp [legCandidates])
  have m1 : ((1, 1) : ℤ × ℤ) ∈ F := memF.2 (by simp [legCandidates])
  have v0 : val (0, 1) = 0 := by simp [val]
  have v1 : val (1, 1) = 1 := by simp [val]
  have vτ : (c.2.2.1 : ℝ) * val (-c.2.2.2.1, c.2.2.1) = -c.2.2.2.1 := by
    simp only [val]; push_cast; field_simp
  have mc1 : c.1.2 ≠ 0 → ∃ q ∈ F, val q = -(c.1.1 : ℝ) / c.1.2 := fun h =>
    let ⟨q, hq, e⟩ := crossing_val h; ⟨q, memF.2 (by simp [legCandidates, hq]), e⟩
  have mc2 : c.2.1.2 ≠ 0 → ∃ q ∈ F, val q = -(c.2.1.1 : ℝ) / c.2.1.2 := fun h =>
    let ⟨q, hq, e⟩ := crossing_val h; ⟨q, memF.2 (by simp [legCandidates, hq]), e⟩
  rcases le_total (val (-c.2.2.2.1, c.2.2.1)) t with hτ | hτ
  · -- the largest candidate below `t`
    obtain ⟨q, hq, hmax⟩ := (F.filter (val · ≤ t)).exists_max_image val
      ⟨_, Finset.mem_filter.2 ⟨mτ, hτ⟩⟩
    obtain ⟨hqF, hqt⟩ := Finset.mem_filter.1 hq
    have g0 := hmax _ (Finset.mem_filter.2 ⟨m0, by rw [v0]; exact h0⟩)
    have gτ := hmax _ (Finset.mem_filter.2 ⟨mτ, hτ⟩)
    rw [v0] at g0
    have lin (a b : ℤ) (h : 0 ≤ (a : ℝ) + b * t) (m : b ≠ 0 → ∃ q ∈ F, val q = -(a : ℝ) / b) :
        0 ≤ (a : ℝ) + b * val q := by
      rcases lt_trichotomy b 0 with hb | rfl | hb
      · have : (b : ℝ) < 0 := by exact_mod_cast hb
        nlinarith
      · simpa using h
      · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
        obtain ⟨q', h1, h2⟩ := m hb.ne'
        have h3 : val q' ≤ t := by rw [h2, div_le_iff₀ hb']; linarith
        have h4 := hmax q' (Finset.mem_filter.2 ⟨h1, h3⟩)
        rw [h2, div_le_iff₀ hb'] at h4; linarith
    refine ⟨q, memF.1 hqF, (legHolds_iff (legCandidates_pos hA (memF.1 hqF))).2
      ⟨⟨g0, hqt.trans h1⟩, lin _ _ hl1 mc1, lin _ _ hl2 mc2, ?_⟩⟩
    change (c.2.2.1 : ℝ) * val q ^ 2 + 2 * c.2.2.2.1 * val q + c.2.2.2.2 ≤ 0
    nlinarith [mul_nonneg hA'.le (mul_nonneg (sub_nonneg.2 hqt) (sub_nonneg.2 gτ)),
      mul_nonneg hA'.le (mul_nonneg (sub_nonneg.2 hqt) (sub_nonneg.2 hτ))]
  · -- the smallest candidate above `t`
    obtain ⟨q, hq, hmin⟩ := (F.filter (t ≤ val ·)).exists_min_image val
      ⟨_, Finset.mem_filter.2 ⟨mτ, hτ⟩⟩
    obtain ⟨hqF, hqt⟩ := Finset.mem_filter.1 hq
    have g1 := hmin _ (Finset.mem_filter.2 ⟨m1, by rw [v1]; exact h1⟩)
    have gτ := hmin _ (Finset.mem_filter.2 ⟨mτ, hτ⟩)
    rw [v1] at g1
    have lin (a b : ℤ) (h : 0 ≤ (a : ℝ) + b * t) (m : b ≠ 0 → ∃ q ∈ F, val q = -(a : ℝ) / b) :
        0 ≤ (a : ℝ) + b * val q := by
      rcases lt_trichotomy b 0 with hb | rfl | hb
      · have hb' : (b : ℝ) < 0 := by exact_mod_cast hb
        obtain ⟨q', h1, h2⟩ := m hb.ne
        have h3 : t ≤ val q' := by rw [h2, le_div_iff_of_neg hb']; linarith
        have h4 := hmin q' (Finset.mem_filter.2 ⟨h1, h3⟩)
        rw [h2, le_div_iff_of_neg hb'] at h4; linarith
      · simpa using h
      · have : (0 : ℝ) < b := by exact_mod_cast hb
        nlinarith
    refine ⟨q, memF.1 hqF, (legHolds_iff (legCandidates_pos hA (memF.1 hqF))).2
      ⟨⟨h0.trans hqt, g1⟩, lin _ _ hl1 mc1, lin _ _ hl2 mc2, ?_⟩⟩
    change (c.2.2.1 : ℝ) * val q ^ 2 + 2 * c.2.2.2.1 * val q + c.2.2.2.2 ≤ 0
    nlinarith [mul_nonneg hA'.le (mul_nonneg (sub_nonneg.2 hqt) (sub_nonneg.2 gτ)),
      mul_nonneg hA'.le (mul_nonneg (sub_nonneg.2 hqt) (sub_nonneg.2 hτ))]

end Doors
