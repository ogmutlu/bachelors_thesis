import Doors.TwoSat.Reconfiguration

/-!
# VariableFlip 2-SAT is in P (thesis, Theorem 4.8)

To flip `x`, change the assignment as little as possible: every variable whose value is forced by
the new value of `x` gets this value, and all others keep theirs. If `x` can be flipped at all, then
this assignment can be reached, by the majority argument. So the problem reduces to 2-SAT and
2-SAT Reconfiguration. The thesis argues with the implication graph instead.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- The formula together with prescribed values. -/
def withUnits (φ : CNF ℕ) (u : List (ℕ × Bool)) : CNF ℕ := φ ++ u.map fun l => [l]

theorem eval_withUnits {φ : CNF ℕ} {u : List (ℕ × Bool)} {s : ℕ → Bool} :
    (withUnits φ u).eval s = true ↔ φ.eval s = true ∧ ∀ l ∈ u, s l.1 = l.2 := by
  simp [withUnits, CNF.eval_eq_true_iff, or_imp, forall_and]

/-- Given a decision procedure `sat` for 2-SAT: the goal for flipping `x`, as a list of true
variables. A variable is true if this is forced, or if it was true and `false` is not forced. -/
def flipGoal (sat : CNF ℕ → Bool) (φ : CNF ℕ) (l : List ℕ) (x : ℕ) : List ℕ :=
  φ.vars.filter fun v =>
    !sat (withUnits φ [(x, !decide (x ∈ l)), (v, false)]) ||
      (decide (v ∈ l) && sat (withUnits φ [(x, !decide (x ∈ l)), (v, true)]))

section Correctness

variable {sat : CNF ℕ → Bool} {φ : CNF ℕ} {l : List ℕ} {x : ℕ}

theorem sat_withUnits (hsat : ∀ φ, φ ∈ TwoSAT ↔ sat φ = true) (hφ : ∀ c ∈ φ, c.length ≤ 2)
    (u : List (ℕ × Bool)) :
    sat (withUnits φ u) = true ↔ ∃ s, φ.eval s = true ∧ ∀ l ∈ u, s l.1 = l.2 := by
  rw [← hsat]
  constructor
  · rintro ⟨-, s, hs⟩; exact ⟨s, eval_withUnits.1 hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨fun c hc => ?_, s, eval_withUnits.2 hs⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact hφ c hc
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hc; simp

/-- The value `b` of `v` is forced by flipping `x`. -/
def Forced (φ : CNF ℕ) (l : List ℕ) (x v : ℕ) (b : Bool) : Prop :=
  ∀ s : ℕ → Bool, φ.eval s = true → s x = !trueOn l x → s v = b

theorem sat_iff_not_forced (hsat : ∀ φ, φ ∈ TwoSAT ↔ sat φ = true)
    (hφ : ∀ c ∈ φ, c.length ≤ 2) (v : ℕ) (b : Bool) :
    sat (withUnits φ [(x, !decide (x ∈ l)), (v, !b)]) = true ↔ ¬ Forced φ l x v b := by
  rw [sat_withUnits hsat hφ]
  simp only [Forced, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    not_forall, trueOn]
  constructor
  · rintro ⟨s, h1, h2, h3⟩; exact ⟨s, h1, h2, by rw [h3]; cases b <;> simp⟩
  · rintro ⟨s, h1, h2, h3⟩; exact ⟨s, h1, h2, by revert h3; cases s v <;> cases b <;> simp⟩

theorem trueOn_flipGoal (hsat : ∀ φ, φ ∈ TwoSAT ↔ sat φ = true) (hφ : ∀ c ∈ φ, c.length ≤ 2)
    {v : ℕ} (hv : v ∈ φ.vars) :
    trueOn (flipGoal sat φ l x) v = true ↔
      Forced φ l x v true ∨ (trueOn l v = true ∧ ¬ Forced φ l x v false) := by
  have h1 := sat_iff_not_forced (l := l) (x := x) hsat hφ v true
  have h2 := sat_iff_not_forced (l := l) (x := x) hsat hφ v false
  simp only [Bool.not_true, Bool.not_false] at h1 h2
  rw [trueOn, decide_eq_true_eq, flipGoal, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, h2,
    Bool.not_eq_true', ← Bool.not_eq_true, h1, not_not, decide_eq_true_eq, trueOn,
    decide_eq_true_eq]
  exact and_iff_right hv

/-- Forced values are taken, provided `x` can be flipped in some satisfying assignment. -/
theorem flipGoal_forced (hsat : ∀ φ, φ ∈ TwoSAT ↔ sat φ = true) (hφ : ∀ c ∈ φ, c.length ≤ 2)
    {s : ℕ → Bool} (hs : φ.eval s = true) (hx : s x = !trueOn l x) {v : ℕ} (hv : v ∈ φ.vars)
    {b : Bool} (h : Forced φ l x v b) : trueOn (flipGoal sat φ l x) v = b := by
  have key := trueOn_flipGoal (l := l) (x := x) hsat hφ hv
  cases b with
  | true => exact key.2 (.inl h)
  | false =>
    rw [← Bool.not_eq_true, key]
    rintro (h' | ⟨-, h'⟩)
    · have := (h s hs hx).symm.trans (h' s hs hx); cases this
    · exact h' h

/-- Values that change are forced. -/
theorem forced_of_ne (hsat : ∀ φ, φ ∈ TwoSAT ↔ sat φ = true) (hφ : ∀ c ∈ φ, c.length ≤ 2)
    {v : ℕ} (hv : v ∈ φ.vars) (h : trueOn l v ≠ trueOn (flipGoal sat φ l x) v) :
    Forced φ l x v (trueOn (flipGoal sat φ l x) v) := by
  have key := trueOn_flipGoal (l := l) (x := x) hsat hφ hv
  cases hg : trueOn (flipGoal sat φ l x) v with
  | true =>
    rcases key.1 hg with h' | ⟨h', -⟩
    · exact h'
    · exact absurd (h'.trans hg.symm) h
  | false =>
    rw [hg, ne_eq, Bool.not_eq_false] at h
    by_contra hf
    rw [key.2 (.inr ⟨h, hf⟩)] at hg
    cases hg

/-- The goal satisfies the formula. -/
theorem eval_flipGoal (hsat : ∀ φ, φ ∈ TwoSAT ↔ sat φ = true) (hφ : ∀ c ∈ φ, c.length ≤ 2)
    (hl : φ.eval (trueOn l) = true) {s : ℕ → Bool} (hs : φ.eval s = true)
    (hx : s x = !trueOn l x) : φ.eval (trueOn (flipGoal sat φ l x)) = true := by
  have hforced := fun {v} (hv : v ∈ φ.vars) {b} =>
    flipGoal_forced (l := l) (x := x) hsat hφ hs hx hv (b := b)
  have hkeep : ∀ {v}, v ∈ φ.vars → ¬ Forced φ l x v (!trueOn l v) →
      trueOn (flipGoal sat φ l x) v = trueOn l v := by
    intro v hv h
    by_contra hne
    have := forced_of_ne hsat hφ hv (Ne.symm hne)
    rw [Bool.eq_not_of_ne hne] at this
    exact h this
  rw [CNF.eval_eq_true_iff] at hl ⊢
  intro c hc
  have hlc := hl c hc
  have hvars : ∀ p ∈ c, p.1 ∈ φ.vars := fun p hp => CNF.mem_vars.2 ⟨c, hc, p.2, hp⟩
  rcases clause_cases (hφ c hc) with rfl | ⟨⟨v, a⟩, rfl⟩ | ⟨⟨v, a⟩, ⟨w, b⟩, rfl⟩
  · simp at hlc
  · have : Forced φ l x v a := fun s hs _ => by
      simpa using (CNF.eval_eq_true_iff _ _).1 hs _ hc
    simpa using hforced (hvars (v, a) (by simp)) this
  · have hv := hvars (v, a) (by simp)
    have hw := hvars (w, b) (by simp)
    have hcl : ∀ s : ℕ → Bool, φ.eval s = true → s v = a ∨ s w = b := fun s hs => by
      simpa using (CNF.eval_eq_true_iff _ _).1 hs _ hc
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
      Literal.eval_eq_true_iff] at hlc ⊢
    by_cases h1 : Forced φ l x v (!a)
    · exact .inr (hforced hw fun s hs hx => (hcl s hs).resolve_left (by simp [h1 s hs hx]))
    by_cases h2 : Forced φ l x w (!b)
    · exact .inl (hforced hv fun s hs hx => (hcl s hs).resolve_right (by simp [h2 s hs hx]))
    rcases hlc with h | h
    · exact .inl ((hkeep hv (by rwa [h])).trans h)
    · exact .inr ((hkeep hw (by rwa [h])).trans h)

/-- Flipping `x` reduces to satisfiability with the new value of `x`, and to reaching the goal. -/
theorem flip_iff (hsat : ∀ φ, φ ∈ TwoSAT ↔ sat φ = true) (hφ : ∀ c ∈ φ, c.length ≤ 2)
    (hl : φ.eval (trueOn l) = true) (hxφ : x ∈ φ.vars) :
    (∃ t, Flips φ (trueOn l) t ∧ t x ≠ trueOn l x) ↔
      sat (withUnits φ [(x, !decide (x ∈ l))]) = true ∧ CanReach φ l (flipGoal sat φ l x) := by
  constructor
  · rintro ⟨t, ht, htx⟩
    have hts := Flips.eval ht hl
    have htx' : t x = !trueOn l x := Bool.eq_not_of_ne htx
    refine ⟨(sat_withUnits hsat hφ _).2 ⟨t, hts, by simpa [trueOn] using htx'⟩, ?_⟩
    have hg := eval_flipGoal hsat hφ hl hts htx'
    have hpath := (Flips.maj hφ hl hg ht).lift id fun _ _ h => h.1
    refine ⟨_, by simpa [Function.onFun] using hpath, fun v hv => ?_⟩
    by_cases h : trueOn l v = trueOn (flipGoal sat φ l x) v
    · simp [h]
    · have := forced_of_ne hsat hφ hv h t hts htx'
      simp [this]
  · rintro ⟨h, u, hu, hut⟩
    obtain ⟨s, hs, hsx⟩ := (sat_withUnits hsat hφ _).1 h
    have hsx' : s x = !trueOn l x := by simpa [trueOn] using hsx
    refine ⟨u, hu, ?_⟩
    rw [hut x hxφ, flipGoal_forced hsat hφ hs hsx' hxφ (b := !trueOn l x) fun _ _ h => h]
    simp

end Correctness

/-- The decision procedure for VariableFlip 2-SAT, from one for 2-SAT. -/
def decideVariableFlip (sat : CNF ℕ → Bool) (y : VariableFlipInstance) : Bool :=
  decide (y.target ∈ y.formula.vars) &&
    (sat (withUnits y.formula [(y.target, !decide (y.target ∈ y.start))]) &&
      decideReconfiguration ⟨y.formula, y.start, flipGoal sat y.formula y.start y.target⟩)

theorem decideVariableFlip_iff {sat : CNF ℕ → Bool} (hsat : ∀ φ, φ ∈ TwoSAT ↔ sat φ = true)
    (y : VariableFlipInstance) : y ∈ VariableFlipTwoSat ↔ decideVariableFlip sat y = true := by
  obtain ⟨φ, l, x⟩ := y
  simp only [decideVariableFlip, Bool.and_eq_true, decide_eq_true_eq, ← decideReconfiguration_iff]
  constructor
  · rintro ⟨hφ, hl, hx, h⟩
    obtain ⟨h1, h2⟩ := (flip_iff hsat hφ hl hx).1 h
    obtain ⟨s, hs, hsx⟩ := (sat_withUnits hsat hφ _).1 h1
    exact ⟨hx, h1, hφ, hl, eval_flipGoal hsat hφ hl hs (by simpa [trueOn] using hsx), h2⟩
  · rintro ⟨hx, h1, hφ, hl, -, h2⟩
    exact ⟨hφ, hl, hx, (flip_iff hsat hφ hl hx).2 ⟨h1, h2⟩⟩

/-! ### Polynomial time -/

theorem exists_twoSat_decider : ∃ sat : CNF ℕ → Bool,
    ComputableInPolyTime sat encCNF encBool ∧ ∀ φ, φ ∈ TwoSAT ↔ sat φ = true :=
  mem_P.1 (NL_subset_P TwoSAT.mem_NL)

@[fun_prop]
theorem computable_withUnits :
    ComputableInPolyTime (fun p : CNF ℕ × List (ℕ × Bool) => withUnits p.1 p.2)
      (encProd encCNF (encList (encProd encNat encBool))) encCNF := by
  unfold withUnits encCNF; polytime

theorem computable_flipGoal {sat : CNF ℕ → Bool} (h : ComputableInPolyTime sat encCNF encBool) :
    ComputableInPolyTime (fun y : VariableFlipInstance => flipGoal sat y.formula y.start y.target)
      encVariableFlip (encList encNat) := by
  unfold flipGoal; polytime

theorem computable_decideVariableFlip {sat : CNF ℕ → Bool}
    (h : ComputableInPolyTime sat encCNF encBool) :
    ComputableInPolyTime (decideVariableFlip sat) encVariableFlip encBool := by
  have h1 := computable_flipGoal h
  have h2 := computable_decideReconfiguration
  have h3 : ComputableInPolyTime (fun y : VariableFlipInstance => decideReconfiguration
      ⟨y.formula, y.start, flipGoal sat y.formula y.start y.target⟩) encVariableFlip encBool :=
    h2.comp (by polytime)
  unfold decideVariableFlip; polytime

/-- Theorem 4.8. -/
theorem variableFlip_mem_P : VariableFlipTwoSat ∈ P encVariableFlip :=
  let ⟨_, h, hsat⟩ := exists_twoSat_decider
  mem_P.2 ⟨_, computable_decideVariableFlip h, decideVariableFlip_iff hsat⟩

end Doors
