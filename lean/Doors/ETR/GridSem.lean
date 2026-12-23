import Doors.ETR.GridDraw

/-!
# What a grid means

A solution of a grid's system gives corner values that satisfy every tile's relation; conversely,
corner values in `[1/2, 2]` that satisfy every tile's relation extend to a solution.
-/

namespace Doors.ETR.StageB

open Doors Doors.ETR

section

variable {R C : ℕ} {K : ℕ → ℕ → TK}

theorem system_valid : (system R C K).Valid := by
  intro c hc x hx
  rw [constraintVars_eq] at hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hc
  obtain ⟨he, hw, hcr⟩ := mem_allRecs.1 hr
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  exact glob_lt he hw ((cons_ok _ _ hcr).2.1 u hu)

theorem holds_type {v : ℕ → ℝ} {a : Atom} :
    (a.1 = 0 → (a.Holds v ↔ v a.2.1 = 1)) ∧ (a.1 = 1 → (a.Holds v ↔ v a.2.1 + v a.2.2.1 ≤ v a.2.2.2)) ∧
    (a.1 = 2 → (a.Holds v ↔ v a.2.2.2 ≤ v a.2.1 + v a.2.2.1)) ∧ (a.1 = 3 → (a.Holds v ↔ v a.2.1 * v a.2.2.1 ≤ 1)) ∧
    (a.1 = 4 → (a.Holds v ↔ 1 ≤ v a.2.1 * v a.2.2.1)) := by
  obtain ⟨t, x, y, z⟩ := a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro (rfl : t = _) <;> rfl

/-- The constraints of a grid hold exactly when the constraints of every tile hold. -/
theorem holds_iff (v : ℕ → ℝ) : ((∀ x ∈ (system R C K).one, v x = 1) ∧
    (∀ c ∈ (system R C K).addLe, v c.1.1 + v c.1.2 ≤ v c.2) ∧ (∀ c ∈ (system R C K).addGe, v c.2 ≤ v c.1.1 + v c.1.2) ∧
    (∀ c ∈ (system R C K).mulLe, v c.1 * v c.2 ≤ 1) ∧ (∀ c ∈ (system R C K).mulGe, 1 ≤ v c.1 * v c.2)) ↔
      ∀ e < C, ∀ w < R, ∀ c ∈ (K e w).cons, Atom.Holds (v ∘ glob R e w) c.1 := by
  simp only [system, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ e he w hw c hc
    have mem : ∀ t, c.1.1 = t → ((e, w), c) ∈ recs R C K t := fun t ht => mem_recs.2 ⟨he, hw, hc, ht⟩
    have := (cons_ok _ _ hc).1
    have : c.1.1 = 0 ∨ c.1.1 = 1 ∨ c.1.1 = 2 ∨ c.1.1 = 3 ∨ c.1.1 = 4 := by omega
    rcases this with ht | ht | ht | ht | ht
    · rw [holds_type.1 ht]; exact h0 _ (mem 0 ht)
    · rw [holds_type.2.1 ht]; exact h1 _ (mem 1 ht)
    · rw [holds_type.2.2.1 ht]; exact h2 _ (mem 2 ht)
    · rw [holds_type.2.2.2.1 ht]; exact h3 _ (mem 3 ht)
    · rw [holds_type.2.2.2.2 ht]; exact h4 _ (mem 4 ht)
  · intro h
    have get : ∀ t r, r ∈ recs R C K t → r.2.1.1 = t ∧ Atom.Holds (v ∘ glob R r.1.1 r.1.2) r.2.1 := by
      intro t r hr
      obtain ⟨he, hw, hc, ht⟩ := mem_recs.1 hr
      exact ⟨ht, h _ he _ hw _ hc⟩
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨ht, H⟩ := get 0 r hr; exact (holds_type.1 ht).1 H
    · obtain ⟨ht, H⟩ := get 1 r hr; exact (holds_type.2.1 ht).1 H
    · obtain ⟨ht, H⟩ := get 2 r hr; exact (holds_type.2.2.1 ht).1 H
    · obtain ⟨ht, H⟩ := get 3 r hr; exact (holds_type.2.2.2.1 ht).1 H
    · obtain ⟨ht, H⟩ := get 4 r hr; exact (holds_type.2.2.2.2 ht).1 H

/-- **Soundness of a grid.** -/
theorem grid_sound {v : ℕ → ℝ} (hv : (system R C K).Solution v) {e w : ℕ} (he : e < C) (hw : w < R) :
    (K e w).rel (v (num R e w 0)) (v (num R e w 1)) (v (num R (e + 1) w 0)) (v (num R e (w + 1) 1)) :=
  TK.sound (K e w) (v ∘ glob R e w) ((holds_iff v).1 hv.2 e he w hw)

/-- The assignment of a grid, from the values of the corners. -/
noncomputable def gridVal (H B : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  (kindAt R C K (i / 10 / (R + 1)) (i / 10 % (R + 1))).assign (H (i / 10 / (R + 1)) (i / 10 % (R + 1)))
    (B (i / 10 / (R + 1)) (i / 10 % (R + 1))) (H (i / 10 / (R + 1) + 1) (i / 10 % (R + 1)))
    (B (i / 10 / (R + 1)) (i / 10 % (R + 1) + 1)) (nameOf (i % 10))

theorem gridVal_num {H B : ℕ → ℕ → ℝ} {e w k : ℕ} (hw : w ≤ R) (hk : k < 10) :
    gridVal (R := R) (C := C) (K := K) H B (num R e w k) =
      (kindAt R C K e w).assign (H e w) (B e w) (H (e + 1) w) (B e (w + 1)) (nameOf k) := by
  obtain ⟨a1, a2, a3⟩ := num_div (e := e) hw hk
  rw [gridVal, a1, a2, a3]

theorem gridVal_glob {H B : ℕ → ℕ → ℝ} {e w u : ℕ} (he : e < C) (hw : w < R) (hu : u < 12) :
    gridVal (R := R) (C := C) (K := K) H B (glob R e w u) =
      (K e w).assign (H e w) (B e w) (H (e + 1) w) (B e (w + 1)) u := by
  obtain ⟨e', w', k, h, hk, ⟨h1, h2, h', -⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
    glob_num (R := R) (e := e) (w := w) hu
  · rw [h, gridVal_num (by omega) hk, h1, h2, h', kindAt_eq he hw]
  · subst h1 h2 h3 h4
    rw [h, gridVal_num (by omega) (by omega)]
    simp [TK.assign, corner, nameOf]
  · subst h1 h2 h3 h4
    rw [h, gridVal_num (by omega) (by omega)]
    simp [TK.assign, corner, nameOf]

/-- **Completeness of a grid.** -/
theorem grid_complete {H B : ℕ → ℕ → ℝ} (hH : ∀ e w, InRange (H e w)) (hB : ∀ e w, InRange (B e w))
    (hrel : ∀ e < C, ∀ w < R, (K e w).rel (H e w) (B e w) (H (e + 1) w) (B e (w + 1))) :
    (system R C K).Solution (gridVal (R := R) (C := C) (K := K) H B) := by
  refine ⟨fun x hx => ?_, (holds_iff _).2 fun e he w hw c hc => ?_⟩
  · obtain ⟨e, w, k, rfl, -, hw, hk⟩ := exists_num hx
    rw [gridVal_num hw hk]
    have hr : (kindAt R C K e w).rel (H e w) (B e w) (H (e + 1) w) (B e (w + 1)) := by
      unfold kindAt
      split
      · rename_i h; exact hrel e h.1 w h.2
      · trivial
    by_cases hk2 : k < 2
    · have : nameOf k = k := by simp [nameOf, hk2]
      rw [this]
      interval_cases k <;> simp only [TK.assign, corner] <;> norm_num
      · exact ⟨(hH e w).1, (hH e w).2.trans (by norm_num)⟩
      · exact ⟨(hB e w).1, (hB e w).2.trans (by norm_num)⟩
    · have : nameOf k = k + 2 := by simp [nameOf, hk2]
      rw [this]
      exact ((kindAt R C K e w).complete hr (hH e w) (hB e w)).2 _ (by omega) (by omega)
  · have H1 := ((K e w).complete (hrel e he w hw) (hH e w) (hB e w)).1 c hc
    refine (Atom.holds_congr fun i hi => ?_).1 H1
    obtain ⟨a1, a2, a3⟩ := atom_names _ _ hc
    simp only [Atom.vars, List.mem_cons, List.not_mem_nil, or_false] at hi
    have hi' : i < 12 := by rcases hi with rfl | rfl | rfl <;> assumption
    exact (gridVal_glob he hw hi').symm

end

end Doors.ETR.StageB
