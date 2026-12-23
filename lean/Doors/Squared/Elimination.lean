import Mathlib

/-!
# Feasibility of linear inequalities in two variables

Fourier-Motzkin elimination, as a program on integers. It decides whether two squared doors
interfere.
-/

namespace Doors

/-- The integers `(p, q, r)` stand for the inequality `0 ≤ p * s + q * t + r`. -/
abbrev Ineq := ℤ × ℤ × ℤ

/-- The inequality holds for the given values. -/
def Ineq.Holds (c : Ineq) (s t : ℝ) : Prop := 0 ≤ c.1 * s + c.2.1 * t + c.2.2

/-- Eliminate `s`: keep the inequalities without `s` and combine each lower bound with each upper
bound. -/
def elimFst (L : List Ineq) : List (ℤ × ℤ) :=
  (L.filter fun c => decide (c.1 = 0)).map (fun c => c.2) ++
    L.flatMap fun c => (L.filter fun d => decide (0 < c.1) && decide (d.1 < 0)).map fun d =>
      (c.1 * d.2.1 - d.1 * c.2.1, c.1 * d.2.2 - d.1 * c.2.2)

/-- Eliminate `t` in the same way. -/
def elimSnd (L : List (ℤ × ℤ)) : List ℤ :=
  (L.filter fun c => decide (c.1 = 0)).map (fun c => c.2) ++
    L.flatMap fun c => (L.filter fun d => decide (0 < c.1) && decide (d.1 < 0)).map fun d =>
      c.1 * d.2 - d.1 * c.2

/-- The system of inequalities has a real solution. -/
def feasible (L : List Ineq) : Bool := (elimSnd (elimFst L)).all fun r => decide (0 ≤ r)

/-- One variable: a finite system `0 ≤ p i * s + r i` is solvable iff the inequalities without `s`
hold and every lower bound is at most every upper bound. -/
theorem exists_solution_iff {ι : Type*} (L : List ι) (p r : ι → ℝ) :
    (∃ s, ∀ i ∈ L, 0 ≤ p i * s + r i) ↔
      (∀ i ∈ L, p i = 0 → 0 ≤ r i) ∧
        ∀ i ∈ L, ∀ j ∈ L, 0 < p i → p j < 0 → 0 ≤ p i * r j - p j * r i := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun i hi h => by simpa [h] using hs i hi, fun i hi j hj h1 h2 => ?_⟩
    have h3 := mul_nonneg h1.le (hs j hj)
    have h4 := mul_nonneg (neg_pos.2 h2).le (hs i hi)
    nlinarith
  · rintro ⟨h0, h⟩
    set A := (L.toFinset.filter fun i => 0 < p i) with hA
    set B := (L.toFinset.filter fun i => p i < 0) with hB
    have key : ∃ s, (∀ i ∈ A, -r i / p i ≤ s) ∧ ∀ j ∈ B, s ≤ -r j / p j := by
      have hAB : ∀ i ∈ A, ∀ j ∈ B, -r i / p i ≤ -r j / p j := by
        intro i hi j hj
        simp only [hA, hB, Finset.mem_filter, List.mem_toFinset] at hi hj
        have h3 := h i hi.1 j hj.1 hi.2 hj.2
        rw [← neg_div_neg_eq (-r j), div_le_div_iff₀ hi.2 (neg_pos.2 hj.2)]
        nlinarith
      rcases A.eq_empty_or_nonempty with hAe | hAn
      · rcases B.eq_empty_or_nonempty with hBe | hBn
        · exact ⟨0, by simp [hAe], by simp [hBe]⟩
        · exact ⟨B.inf' hBn fun j => -r j / p j, by simp [hAe],
            fun j hj => Finset.inf'_le _ hj⟩
      · exact ⟨A.sup' hAn fun i => -r i / p i, fun i hi => Finset.le_sup' (fun i => -r i / p i) hi,
          fun j hj => Finset.sup'_le _ _ fun i hi => hAB i hi j hj⟩
    obtain ⟨s, hs1, hs2⟩ := key
    refine ⟨s, fun i hi => ?_⟩
    rcases lt_trichotomy (p i) 0 with hp | hp | hp
    · have := hs2 i (by simp [hB, hi, hp])
      rw [le_div_iff_of_neg hp] at this
      linarith
    · simpa [hp] using h0 i hi hp
    · have := hs1 i (by simp [hA, hi, hp])
      rw [div_le_iff₀ hp] at this
      linarith

theorem elimFst_iff (L : List Ineq) (t : ℝ) :
    (∃ s, ∀ c ∈ L, c.Holds s t) ↔ ∀ c ∈ elimFst L, 0 ≤ (c.1 : ℝ) * t + c.2 := by
  have h := exists_solution_iff L (fun c => (c.1 : ℝ)) fun c => (c.2.1 : ℝ) * t + c.2.2
  simp only [Ineq.Holds, add_assoc] at h ⊢
  rw [h]
  simp only [elimFst, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    decide_eq_true_eq, Bool.and_eq_true, or_imp, forall_and, forall_exists_index, and_imp]
  refine and_congr ?_ ?_
  · constructor
    · rintro h _ c hc h0 rfl; exact h c hc (by exact_mod_cast h0)
    · intro h c hc h0; exact h _ c hc (by exact_mod_cast h0) rfl
  · constructor
    · rintro h _ c hc d hd h1 h2 rfl
      have := h c hc d hd (by exact_mod_cast h1) (by exact_mod_cast h2)
      push_cast; linarith
    · intro h c hc d hd h1 h2
      have := h _ c hc d hd (by exact_mod_cast h1) (by exact_mod_cast h2) rfl
      push_cast at this; linarith

theorem elimSnd_iff (L : List (ℤ × ℤ)) :
    (∃ t : ℝ, ∀ c ∈ L, 0 ≤ (c.1 : ℝ) * t + c.2) ↔ ∀ r ∈ elimSnd L, 0 ≤ r := by
  rw [exists_solution_iff L (fun c => (c.1 : ℝ)) fun c => (c.2 : ℝ)]
  simp only [elimSnd, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    decide_eq_true_eq, Bool.and_eq_true, or_imp, forall_and, forall_exists_index, and_imp]
  refine and_congr ?_ ?_
  · constructor
    · rintro h _ c hc h0 rfl; exact_mod_cast h c hc (by exact_mod_cast h0)
    · intro h c hc h0; exact_mod_cast h _ c hc (by exact_mod_cast h0) rfl
  · constructor
    · rintro h _ c hc d hd h1 h2 rfl
      exact_mod_cast h c hc d hd (by exact_mod_cast h1) (by exact_mod_cast h2)
    · intro h c hc d hd h1 h2
      exact_mod_cast h _ c hc d hd (by exact_mod_cast h1) (by exact_mod_cast h2) rfl

/-- The elimination is correct. -/
theorem feasible_iff (L : List Ineq) : feasible L = true ↔ ∃ s t, ∀ c ∈ L, c.Holds s t := by
  rw [exists_comm]
  simp only [elimFst_iff, elimSnd_iff, feasible, List.all_eq_true, decide_eq_true_eq]

end Doors
