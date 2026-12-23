import Doors.ETR.Tiles

/-!
# What the tiles mean

Each tile forces a relation between the values of its corners, and every corner values in
`[1/2, 2]` that satisfy it extend to inner values in `[1/2, 4]`.
-/

namespace Doors.ETR.StageB

open Doors.ETR

/-- The values of the corners, by name. -/
def corner (l b r t : ℝ) (u : ℕ) : ℝ := if u = 0 then l else if u = 1 then b else if u = 2 then r else t

/-- The relation a tile forces between its left, bottom, right and top corner. -/
def TK.rel : TK → ℝ → ℝ → ℝ → ℝ → Prop
  | cross, l, b, r, t => r = l ∧ t = b
  | tap, l, _, r, t => r = l ∧ t = l
  | turnR, _, b, r, _ => r = b
  | turnL, l, b, _, _ => l = b
  | empty, _, _, _, _ => True
  | mid0, l, b, r, t => Atom.Holds (corner l b r t) (0, 0, 1, 2)
  | mid1, l, b, r, t => Atom.Holds (corner l b r t) (1, 0, 1, 2)
  | mid2, l, b, r, t => Atom.Holds (corner l b r t) (2, 0, 1, 2)
  | mid3, l, b, r, t => Atom.Holds (corner l b r t) (3, 0, 1, 2)
  | mid4, l, b, r, t => Atom.Holds (corner l b r t) (4, 0, 1, 2)

/-- The values of the inner names, from the left and the bottom corner. -/
noncomputable def TK.fill : TK → ℝ → ℝ → ℕ → ℝ
  | cross, l, b, u => if u < 6 then l else if u < 8 then b else l + b
  | tap, l, _, u => if u = 4 then 1 / l else 1
  | turnR, _, b, u => if u = 4 then 1 / b else 1
  | turnL, _, b, u => if u = 4 then 1 / b else 1
  | _, _, _, _ => 1

/-- The values of all names. -/
noncomputable def TK.assign (k : TK) (l b r t : ℝ) (u : ℕ) : ℝ := if u < 4 then corner l b r t u else k.fill l b u

theorem holds_one' (v : ℕ → ℝ) (a b c : ℕ) : Atom.Holds v (0, a, b, c) ↔ v a = 1 := Iff.rfl
theorem holds_le' (v : ℕ → ℝ) (a b c : ℕ) : Atom.Holds v (1, a, b, c) ↔ v a + v b ≤ v c := Iff.rfl
theorem holds_ge' (v : ℕ → ℝ) (a b c : ℕ) : Atom.Holds v (2, a, b, c) ↔ v c ≤ v a + v b := Iff.rfl
theorem holds_mle' (v : ℕ → ℝ) (a b c : ℕ) : Atom.Holds v (3, a, b, c) ↔ v a * v b ≤ 1 := Iff.rfl
theorem holds_mge' (v : ℕ → ℝ) (a b c : ℕ) : Atom.Holds v (4, a, b, c) ↔ 1 ≤ v a * v b := Iff.rfl

theorem inv_eq {a h c : ℝ} (h1 : a * h ≤ 1) (h2 : 1 ≤ a * h) (h3 : h * c ≤ 1) (h4 : 1 ≤ h * c) : c = a := by
  have e1 : a * h = 1 := le_antisymm h1 h2
  have e2 : h * c = 1 := le_antisymm h3 h4
  have hh : h ≠ 0 := by rintro rfl; simp at e1
  have : h * c = h * a := by rw [e2, mul_comm, e1]
  exact mul_left_cancel₀ hh this

/-- **Soundness of the tiles.** -/
theorem TK.sound (k : TK) (v : ℕ → ℝ) (h : ∀ c ∈ k.cons, Atom.Holds v c.1) : k.rel (v 0) (v 1) (v 2) (v 3) := by
  cases k <;> simp only [TK.cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    holds_one', holds_le', holds_ge', holds_mle', holds_mge'] at h <;>
    simp only [TK.rel, holds_one', holds_le', holds_ge', holds_mle', holds_mge', corner] <;> norm_num
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := h
    constructor <;> linarith
  · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
    exact ⟨inv_eq c1 c2 c3 c4, inv_eq c1 c2 c5 c6⟩
  · obtain ⟨c1, c2, c3, c4⟩ := h
    exact inv_eq c1 c2 c3 c4
  · obtain ⟨c1, c2, c3, c4⟩ := h
    exact inv_eq c1 c2 c3 c4
  all_goals exact h

/-- **Completeness of the tiles.** -/
theorem TK.complete (k : TK) {l b r t : ℝ} (hr : k.rel l b r t) (hl : InRange l) (hb : InRange b) :
    (∀ c ∈ k.cons, Atom.Holds (k.assign l b r t) c.1) ∧
      ∀ u, 4 ≤ u → u < 12 → 1 / 2 ≤ k.assign l b r t u ∧ k.assign l b r t u ≤ 4 := by
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨hb1, hb2⟩ := hb
  have hl0 : l ≠ 0 := by intro h; rw [h] at hl1; norm_num at hl1
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb1; norm_num at hb1
  have il : 1 / 2 ≤ l⁻¹ ∧ l⁻¹ ≤ 2 := by simpa [InRange, one_div] using inRange_inv ⟨hl1, hl2⟩
  have ib : 1 / 2 ≤ b⁻¹ ∧ b⁻¹ ≤ 2 := by simpa [InRange, one_div] using inRange_inv ⟨hb1, hb2⟩
  refine ⟨?_, fun u hu1 hu2 => ?_⟩
  · cases k <;> simp only [TK.rel, holds_one', holds_le', holds_ge', holds_mle', holds_mge', corner] at hr <;>
      norm_num at hr
    · obtain ⟨rfl, rfl⟩ := hr
      norm_num [TK.cons, TK.assign, TK.fill, corner, holds_one', holds_le', holds_ge', holds_mle', holds_mge']
    · obtain ⟨rfl, rfl⟩ := hr
      norm_num [TK.cons, TK.assign, TK.fill, corner, holds_one', holds_le', holds_ge', holds_mle', holds_mge', hl0]
    · subst hr
      norm_num [TK.cons, TK.assign, TK.fill, corner, holds_one', holds_le', holds_ge', holds_mle', holds_mge', hb0]
    · subst hr
      norm_num [TK.cons, TK.assign, TK.fill, corner, holds_one', holds_le', holds_ge', holds_mle', holds_mge', hb0]
    all_goals norm_num [TK.cons, TK.assign, TK.fill, corner, holds_one', holds_le', holds_ge', holds_mle',
      holds_mge', hr]
  · interval_cases u <;> cases k <;> norm_num [TK.assign, TK.fill] <;>
      exact ⟨by linarith, by linarith⟩

end Doors.ETR.StageB
