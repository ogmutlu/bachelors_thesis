import Doors.Problems

/-!
# Majority and reconfiguration of 2-SAT assignments (thesis, Lemmas 4.3 and 4.4)
-/

namespace Doors

open Cslib.Logic.PL

@[simp] theorem maj_left (a b : Bool) : maj a b a = a := by cases a <;> cases b <;> rfl
@[simp] theorem maj_right (a b : Bool) : maj a b b = b := by cases a <;> cases b <;> rfl
@[simp] theorem maj_self (a b : Bool) : maj a a b = a := by cases a <;> cases b <;> rfl

/-- A clause with at most two literals is empty, a literal, or a pair of literals. -/
theorem clause_cases {c : Clause ℕ} (hc : c.length ≤ 2) :
    c = [] ∨ (∃ l, c = [l]) ∨ ∃ l l', c = [l, l'] := by
  match c, hc with
  | [], _ => exact .inl rfl
  | [l], _ => exact .inr (.inl ⟨l, rfl⟩)
  | [l, l'], _ => exact .inr (.inr ⟨l, l', rfl⟩)

/-- Lemma 4.3. -/
theorem eval_maj {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {r s t : ℕ → Bool}
    (hr : φ.eval r = true) (hs : φ.eval s = true) (ht : φ.eval t = true) :
    φ.eval (fun x => maj (r x) (s x) (t x)) = true := by
  rw [CNF.eval_eq_true_iff] at *
  intro c hc
  have h1 := hr c hc
  have h2 := hs c hc
  have h3 := ht c hc
  rcases clause_cases (hφ c hc) with rfl | ⟨⟨x, a⟩, rfl⟩ | ⟨⟨x, a⟩, ⟨y, b⟩, rfl⟩
  · simp at h1
  · simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk] at *
    generalize r x = r₁, s x = s₁, t x = t₁ at *
    clear hc
    revert r₁ s₁ t₁ a; decide
  · simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk] at *
    generalize r x = r₁, s x = s₁, t x = t₁, r y = r₂, s y = s₂, t y = t₂ at *
    clear hc
    revert r₁ s₁ t₁ r₂ s₂ t₂ a b; decide

/-- Reachability by flips. -/
abbrev Flips (φ : CNF ℕ) : (ℕ → Bool) → (ℕ → Bool) → Prop := Relation.ReflTransGen (FlipStep φ)

theorem Flips.eval {φ : CNF ℕ} {s t : ℕ → Bool} (h : Flips φ s t) (hs : φ.eval s = true) :
    φ.eval t = true := by
  induction h with
  | refl => exact hs
  | tail _ h _ => exact h.1

theorem FlipStep.symm {φ : CNF ℕ} {s t : ℕ → Bool} (hs : φ.eval s = true) (h : FlipStep φ s t) :
    FlipStep φ t s := by
  obtain ⟨-, x, hx, rfl⟩ := h
  exact ⟨hs, x, hx, by simp⟩

theorem Flips.symm {φ : CNF ℕ} {s t : ℕ → Bool} (hs : φ.eval s = true) (h : Flips φ s t) :
    Flips φ t s := by
  induction h with
  | refl => exact .refl
  | tail h₁ h₂ ih => exact .head (h₂.symm (Flips.eval h₁ hs)) ih

/-- A path is mapped to a path by taking the majority with two fixed satisfying assignments, and
the new path only flips variables on which these two differ. -/
theorem Flips.maj {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {s t u w : ℕ → Bool}
    (hs : φ.eval s = true) (ht : φ.eval t = true) (h : Flips φ u w) :
    Relation.ReflTransGen (fun u v => FlipStep φ u v ∧ ∀ x, u x ≠ v x → s x ≠ t x)
      (fun x => maj (s x) (t x) (u x)) (fun x => maj (s x) (t x) (w x)) := by
  induction h with
  | refl => exact .refl
  | @tail v w _ h ih =>
    obtain ⟨hw, x, hx, rfl⟩ := h
    by_cases hst : s x = t x
    · convert ih using 2 with y
      by_cases hy : y = x
      · subst hy; simp [hst]
      · simp [hy]
    · refine ih.tail ⟨⟨eval_maj hφ hs ht hw, x, hx, ?_⟩, ?_⟩
      · funext y
        by_cases hy : y = x
        · subst hy
          simp only [Function.update_self]
          revert hst
          generalize s y = a, t y = b, v y = c
          revert a b c; decide
        · simp [hy]
      · intro y hy
        by_cases hyx : y = x
        · exact hyx ▸ hst
        · simp [hyx] at hy

/-- Lemma 4.4. -/
theorem Flips.differences {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {s t : ℕ → Bool}
    (hs : φ.eval s = true) (h : Flips φ s t) :
    Relation.ReflTransGen (fun u v => FlipStep φ u v ∧ ∀ x, u x ≠ v x → s x ≠ t x) s t := by
  simpa using Flips.maj hφ hs (Flips.eval h hs) h

end Doors
