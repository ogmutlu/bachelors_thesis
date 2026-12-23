import Doors.ETR.Ball

/-!
# A stack machine for terms over the reals

A term word lists the term's tokens in prefix order. Reading them from right to left with a stack computes
the term's value: a constant or a variable is pushed, an operation replaces the two top entries by their sum
or product. The arithmetic half of the reduction imitates this machine with one block of variables per
state of the stack, so that no parsing is needed.
-/

namespace Doors.ETR

open Cslib.Logic.RealArithmetic

/-- One step of the machine. -/
noncomputable def rstep (x : ℕ → ℝ) : TermToken → List ℝ → Option (List ℝ)
  | .inl z, st => some ((z : ℝ) :: st)
  | .inr (.inl i), st => some (x i :: st)
  | .inr (.inr (.inl _)), l :: r :: st => some ((l + r) :: st)
  | .inr (.inr (.inr _)), l :: r :: st => some ((l * r) :: st)
  | .inr (.inr (.inl _)), [] => none
  | .inr (.inr (.inl _)), [_] => none
  | .inr (.inr (.inr _)), [] => none
  | .inr (.inr (.inr _)), [_] => none

/-- Run the machine on tokens, from right to left. -/
noncomputable def rfold (x : ℕ → ℝ) (τ : List TermToken) (st : List ℝ) : Option (List ℝ) :=
  τ.foldr (fun t r => r.bind (rstep x t)) (some st)

theorem rfold_nil (x : ℕ → ℝ) (st : List ℝ) : rfold x [] st = some st := rfl

theorem rfold_cons (x : ℕ → ℝ) (t : TermToken) (τ : List TermToken) (st : List ℝ) :
    rfold x (t :: τ) st = (rfold x τ st).bind (rstep x t) := rfl

theorem foldr_none (x : ℕ → ℝ) (τ : List TermToken) :
    τ.foldr (fun t r => r.bind (rstep x t)) none = none := by
  induction τ with
  | nil => rfl
  | cons t τ ih => simp only [List.foldr_cons, ih, Option.bind_none]

theorem rfold_append (x : ℕ → ℝ) (τ τ' : List TermToken) (st : List ℝ) :
    rfold x (τ ++ τ') st = (rfold x τ' st).bind (rfold x τ) := by
  show (τ ++ τ').foldr _ _ = _
  rw [List.foldr_append]
  change τ.foldr _ (rfold x τ' st) = _
  cases rfold x τ' st with
  | none => exact foldr_none x τ
  | some s => rfl

/-- **The machine computes the value of a term.** -/
theorem rfold_tokens {n : ℕ} (x : ℕ → ℝ) (y : Fin n → ℝ) (hx : ∀ i : Fin n, x i = y i) (t : Term n)
    (st : List ℝ) : rfold x ((encTerm_tokens n t).map TermToken.ofFin) st = some (t.eval y :: st) := by
  induction t generalizing st with
  | const z => rfl
  | var i => simp [encTerm_tokens, TermToken.ofFin, rfold, rstep, Term.eval, hx]
  | add l r hl hr =>
    simp only [encTerm_tokens, List.map_cons, List.map_append, rfold_cons, rfold_append, hr, hl]
    rfl
  | mul l r hl hr =>
    simp only [encTerm_tokens, List.map_cons, List.map_append, rfold_cons, rfold_append, hr, hl]
    rfl

/-- The relation between the slots `s` of a state and the slots `s'` of the next state (to the right), for
the token `t`, with `W` slots. -/
def Step (W : ℕ) (x : ℕ → ℝ) (t : TermToken) (s s' : ℕ → ℝ) : Prop :=
  match t with
  | .inl z => s 0 = z ∧ ∀ k, k + 1 < W → s (k + 1) = s' k
  | .inr (.inl i) => s 0 = x i ∧ ∀ k, k + 1 < W → s (k + 1) = s' k
  | .inr (.inr (.inl _)) => s 0 = s' 0 + s' 1 ∧ ∀ k, 1 ≤ k → k + 1 < W → s k = s' (k + 1)
  | .inr (.inr (.inr _)) => s 0 = s' 0 * s' 1 ∧ ∀ k, 1 ≤ k → k + 1 < W → s k = s' (k + 1)

theorem rfold_drop (x : ℕ → ℝ) (τ : List TermToken) {j : ℕ} (hj : j < τ.length) (st : List ℝ) :
    rfold x (τ.drop j) st = (rfold x (τ.drop (j + 1)) st).bind (rstep x τ[j]) := by
  rw [List.drop_eq_getElem_cons hj, rfold_cons]

/-- **Soundness of the slots.** If consecutive slots are related by the tokens, then the slots hold the
entries of the stack. -/
theorem run_sound {W : ℕ} {x : ℕ → ℝ} {τ : List TermToken} {s : ℕ → ℕ → ℝ} (hW : τ.length < W)
    (hs : ∀ j (hj : j < τ.length), Step W x τ[j] (s j) (s (j + 1))) :
    ∀ d j, j + d = τ.length → ∀ st, rfold x (τ.drop j) [] = some st →
      st.length ≤ d ∧ ∀ k (hk : k < st.length), s j k = st[k] := by
  intro d
  induction d with
  | zero =>
    intro j hj st h
    rw [Nat.add_zero] at hj
    subst hj
    rw [List.drop_length, rfold_nil, Option.some_inj] at h
    subst h
    simp
  | succ d ih =>
    intro j hj st h
    have hjl : j < τ.length := by omega
    rw [rfold_drop x τ hjl] at h
    obtain ⟨st', h', hst⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l1, l2⟩ := ih (j + 1) (by omega) st' h'
    have step := hs j hjl
    rcases ht : τ[j] with z | i | u | u <;> rw [ht] at hst step <;> simp only [Step] at step
    · simp only [rstep, Option.some_inj] at hst
      subst hst
      refine ⟨by simp; omega, fun k hk => ?_⟩
      rcases k with _ | k
      · simpa using step.1
      · simp only [List.getElem_cons_succ]
        rw [step.2 k (by simp at hk; omega)]
        exact l2 k (by simpa using hk)
    · simp only [rstep, Option.some_inj] at hst
      subst hst
      refine ⟨by simp; omega, fun k hk => ?_⟩
      rcases k with _ | k
      · simpa using step.1
      · simp only [List.getElem_cons_succ]
        rw [step.2 k (by simp at hk; omega)]
        exact l2 k (by simpa using hk)
    all_goals
      rcases st' with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp only [rstep, reduceCtorEq] at hst
      simp only [Option.some_inj] at hst
      subst hst
      refine ⟨by simp at l1 ⊢; omega, fun k hk => ?_⟩
      rcases k with _ | k
      · simp only [List.getElem_cons_zero]
        rw [step.1, l2 0 (by simp), l2 1 (by simp)]
        rfl
      · simp only [List.getElem_cons_succ]
        simp only [List.length_cons] at hk l1
        rw [step.2 (k + 1) (by omega) (by omega), l2 (k + 2) (by simp; omega)]
        rfl

/-- Every suffix of a successful run is successful. -/
theorem rfold_drop_isSome {x : ℕ → ℝ} {τ : List TermToken} (h : (rfold x τ []).isSome) :
    ∀ j, (rfold x (τ.drop j) []).isSome := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
    by_cases hj : j < τ.length
    · rw [rfold_drop x τ hj] at ih
      rcases e : rfold x (τ.drop (j + 1)) [] with _ | st
      · rw [e] at ih; simp at ih
      · rfl
    · rw [List.drop_eq_nil_of_le (by omega)]; rfl

/-- The slots of a run: the entries of the stacks, and `0` beyond them. -/
noncomputable def slots (x : ℕ → ℝ) (τ : List TermToken) (j k : ℕ) : ℝ :=
  ((rfold x (τ.drop j) []).getD []).getD k 0

/-- **Completeness of the slots.** The slots of a successful run are related by the tokens. -/
theorem run_complete {W : ℕ} {x : ℕ → ℝ} {τ : List TermToken} (h : (rfold x τ []).isSome) (j : ℕ)
    (hj : j < τ.length) : Step W x τ[j] (slots x τ j) (slots x τ (j + 1)) := by
  have hs := rfold_drop_isSome h j
  have e := rfold_drop x τ hj []
  obtain ⟨st', h'⟩ := Option.isSome_iff_exists.1 (rfold_drop_isSome h (j + 1))
  rw [h', Option.bind_some] at e
  unfold slots
  rw [e, h']
  simp only [Option.getD_some]
  rw [e] at hs
  rcases ht : τ[j] with z | i | u | u <;> rw [ht] at hs <;> simp only [Step]
  · simp [rstep]
  · simp [rstep]
  all_goals
    rcases st' with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp only [rstep, Option.isSome_none,
      Bool.false_eq_true] at hs
    simp only [rstep]
    refine ⟨rfl, fun k hk _ => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp

/-! ### Bounds -/

/-- The product of the sizes of the entries, each at least `1`. -/
noncomputable def pot (st : List ℝ) : ℝ := (st.map fun e => max 1 |e|).prod

theorem one_le_pot (st : List ℝ) : 1 ≤ pot st := by
  induction st with
  | nil => simp [pot]
  | cons a st ih =>
    simp only [pot, List.map_cons, List.prod_cons] at ih ⊢
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih

theorem pot_cons (a : ℝ) (st : List ℝ) : pot (a :: st) = max 1 |a| * pot st := by
  simp [pot]

theorem abs_le_pot {st : List ℝ} {e : ℝ} (h : e ∈ st) : |e| ≤ pot st := by
  induction st with
  | nil => simp at h
  | cons a st ih =>
    rw [pot_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_pot st))
    · exact (ih h).trans (le_mul_of_one_le_left ((zero_le_one).trans (one_le_pot st)) (le_max_left _ _))

theorem pot_tail {A B P Q M c : ℝ} (hM : 1 ≤ M) (hP : 0 ≤ P) (hA : 1 ≤ A) (hB : 1 ≤ B) (p : A * (B * P) ≤ Q)
    (hc : c ≤ 2 * (A * B)) : c * P ≤ Q * (2 * M) := by
  have h1 : c * P ≤ 2 * (A * (B * P)) := by nlinarith
  have h2 : 0 ≤ A * (B * P) := mul_nonneg (by linarith) (mul_nonneg (by linarith) hP)
  nlinarith

/-- **The entries of every stack are bounded** by `(2M) ^ d` after `d` tokens, if constants and variables
are bounded by `M`. -/
theorem run_bound {x : ℕ → ℝ} {τ : List TermToken} {M : ℝ} (hM : 1 ≤ M)
    (hc : ∀ z : ℤ, .inl z ∈ τ → |(z : ℝ)| ≤ M) (hv : ∀ i, .inr (.inl i) ∈ τ → |x i| ≤ M) :
    ∀ d j, j + d = τ.length → ∀ st, rfold x (τ.drop j) [] = some st → pot st ≤ (2 * M) ^ d := by
  intro d
  induction d with
  | zero =>
    intro j hj st h
    rw [Nat.add_zero] at hj
    subst hj
    rw [List.drop_length, rfold_nil, Option.some_inj] at h
    subst h
    simp [pot]
  | succ d ih =>
    intro j hj st h
    have hjl : j < τ.length := by omega
    rw [rfold_drop x τ hjl] at h
    obtain ⟨st', h', hst⟩ := Option.bind_eq_some_iff.1 h
    have p := ih (j + 1) (by omega) st' h'
    have mem := List.getElem_mem hjl
    have hp0 : 0 ≤ pot st' := (zero_le_one).trans (one_le_pot st')
    have h2 : (0 : ℝ) ≤ (2 * M) ^ d := pow_nonneg (by linarith) d
    rw [pow_succ]
    rcases ht : τ[j] with z | i | u | u <;> rw [ht] at hst mem
    · simp only [rstep, Option.some_inj] at hst
      subst hst
      rw [pot_cons, mul_comm ((2 * M) ^ d)]
      exact mul_le_mul (max_le (by linarith) ((hc z mem).trans (by linarith))) p hp0 (by linarith)
    · simp only [rstep, Option.some_inj] at hst
      subst hst
      rw [pot_cons, mul_comm ((2 * M) ^ d)]
      exact mul_le_mul (max_le (by linarith) ((hv i mem).trans (by linarith))) p hp0 (by linarith)
    all_goals
      rcases st' with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp only [rstep, reduceCtorEq] at hst
      simp only [Option.some_inj] at hst
      subst hst
      rw [pot_cons, pot_cons] at p
      rw [pot_cons]
      have q0 : 0 ≤ pot rest := (zero_le_one).trans (one_le_pot rest)
      have ha := le_max_left 1 |a|
      have hb := le_max_left 1 |b|
      have ha' := le_max_right 1 |a|
      have hb' := le_max_right 1 |b|
      refine pot_tail hM q0 ha hb p (max_le (by nlinarith) ?_)
    · exact (abs_add_le a b).trans (by nlinarith)
    · rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

end Doors.ETR
