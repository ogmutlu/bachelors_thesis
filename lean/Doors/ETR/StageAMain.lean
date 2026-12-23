import Doors.ETR.StageAComplete
import CslibFrontier.Logics.RealArithmetic.FormulaEquation
import CslibFrontier.Computability.Complexity.Problems.RealArithmetic

/-!
# The arithmetic half on words

ETR reduces to term words with a real zero by the library's compiler `formulaWordEquation`; a term word becomes
a list of atoms by `StageA.stageA`. A word that is no term word becomes an unsatisfiable list.
-/

namespace Doors.ETR

open Cslib.Logic.RealArithmetic Cslib.Complexity

/-- Term words with a real zero (the library's `RealSingleEquation`). -/
def TermZero : Set (List Bool) :=
  {w | ∃ t : Term w.length, encTerm w.length t = w ∧ ∃ x, t.eval x = 0}

theorem exists_eval_eq_zero_rename {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f) (t : Term n) :
    (∃ x, (t.rename f).eval x = 0) ↔ ∃ x, t.eval x = 0 := by
  simpa only [Formula.rename, Formula.solutionSet, Set.nonempty_def, Set.mem_ofPred_eq] using
    Formula.solutionSet_nonempty_rename hf (.eqZero t)

/-- A term word has a real zero exactly when the term has one, whatever the term's dimension. -/
theorem encTerm_mem_termZero {n : ℕ} (t : Term n) : encTerm n t ∈ TermZero ↔ ∃ x, t.eval x = 0 := by
  let word := encTerm n t
  change (∃ u : Term word.length, encTerm word.length u = word ∧ ∃ x, u.eval x = 0) ↔ _
  obtain ⟨u, hu, _⟩ := Term.evalTermWord_eq_some_iff.mp (Term.evalTermWord_encTerm 1 [] t)
  let f := Fin.castLE (Nat.le_max_left n word.length)
  let g := Fin.castLE (Nat.le_max_right n word.length)
  have htu : t.rename f = u.rename g := (encTerm (max n word.length)).injective <| by
    rw [encTerm_rename f (fun _ => rfl), encTerm_rename g (fun _ => rfl), hu]
  have hzero : (∃ x, t.eval x = 0) ↔ ∃ x, u.eval x = 0 := by
    rw [← exists_eval_eq_zero_rename (Fin.castLE_injective (Nat.le_max_left n word.length)) t,
      htu, exists_eval_eq_zero_rename (Fin.castLE_injective (Nat.le_max_right n word.length)) u]
  refine ⟨fun ⟨v, hv, h⟩ => hzero.mpr ?_, fun h => ⟨u, hu, hzero.mp h⟩⟩
  rwa [← (encTerm word.length).injective (hv.trans hu.symm)]

/-- The term of an ETR word. -/
noncomputable def etrTerm (w : List Bool) : List Bool := encTerm (formulaEquationArity w) (formulaWordEquation true w)

/-- **ETR reduces to term words with a zero.** -/
theorem mem_ETR_iff_termZero (w : List Bool) : w ∈ ETR ↔ etrTerm w ∈ TermZero := by
  rw [mem_ETR_iff_ofWord, etrTerm, encTerm_mem_termZero]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, _, hy⟩ := (formulaWordEquation_eval_zero_iff true w x).mpr hx
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, (formulaWordEquation_eval_zero_iff true w _).mp ⟨y, rfl, hy⟩⟩

namespace StageA

/-- The word encodes a term. -/
def valid (w : List Bool) : Bool := (Term.evalTermWord 1 [] w).isSome

/-- The tokens of a word. -/
def tokens (w : List Bool) : List TermToken := (termTokensDecoder.decode w).getD []

/-- **The arithmetic half**: atoms for a word. -/
def stageA (w : List Bool) : List Atom :=
  if valid w then atoms w.length (tokens w) else [Atom.one 0, Atom.addLe 0 0 0]

theorem valid_iff (w : List Bool) : valid w = true ↔ ∃ t : Term w.length, encTerm w.length t = w := by
  rw [valid, Option.isSome_iff_exists]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨t, ht, -⟩ := Term.evalTermWord_eq_some_iff.1 hr
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, ht ▸ Term.evalTermWord_encTerm 1 [] t⟩

theorem tokens_eq {w : List Bool} {t : Term w.length} (h : encTerm w.length t = w) :
    tokens w = (encTerm_tokens w.length t).map TermToken.ofFin := by
  rw [tokens]
  conv_lhs => rw [← h]
  rw [termTokensDecoder_decode_encTerm]
  rfl

theorem mem_inl {n : ℕ} {l : List (ℤ ⊕ Fin n ⊕ Unit ⊕ Unit)} {z : ℤ} (h : .inl z ∈ l.map TermToken.ofFin) :
    .inl z ∈ l := by
  obtain ⟨a, ha, e⟩ := List.mem_map.1 h
  rcases a with z' | a <;> simp [TermToken.ofFin] at e
  exact e ▸ ha

theorem mem_var {n : ℕ} {l : List (ℤ ⊕ Fin n ⊕ Unit ⊕ Unit)} {i : ℕ} (h : .inr (.inl i) ∈ l.map TermToken.ofFin) :
    i < n := by
  obtain ⟨a, -, e⟩ := List.mem_map.1 h
  rcases a with z' | i' | u <;> simp [TermToken.ofFin] at e
  exact e ▸ i'.2

/-- Facts about the tokens of a term word. -/
theorem token_facts {w : List Bool} {t : Term w.length} (h : encTerm w.length t = w) :
    (tokens w).length ≤ w.length ∧ (∀ z : ℤ, .inl z ∈ tokens w → z.natAbs < 2 ^ (w.length + 1)) ∧
      ∀ i, .inr (.inl i) ∈ tokens w → i < w.length := by
  rw [tokens_eq h]
  refine ⟨?_, fun z hz => ?_, fun i hi => mem_var hi⟩
  · rw [List.length_map]
    have := tokens_length_le t
    rwa [h] at this
  · have := const_bound t (mem_inl hz)
    rw [h] at this
    exact this.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- **Soundness of the arithmetic half.** -/
theorem stageA_sound {w : List Bool} {v : ℕ → ℝ} (H : AllHold v (stageA w)) : w ∈ TermZero := by
  unfold stageA at H
  split at H
  · rename_i hv
    obtain ⟨t, ht⟩ := (valid_iff w).1 hv
    obtain ⟨hlen, hz, -⟩ := token_facts ht
    rw [tokens_eq ht] at H hlen hz
    exact ⟨t, ht, atoms_sound hlen hz H⟩
  · simp only [allHold_cons, Atom.holds_one, Atom.holds_addLe, allHold_nil] at H
    obtain ⟨h1, h2, -⟩ := H
    rw [h1] at h2
    norm_num at h2

/-- `ε` times a power of two. -/
theorem eps_mul_pow_le {L N : ℕ} (h : N + 4 ≤ 4 * 2 ^ K L) : epsVal L * 2 ^ N ≤ 1 / 16 := by
  have e : epsVal L = 1 / 2 ^ (4 * 2 ^ K L) := by
    rw [epsVal, pow_mul, one_div_pow]; norm_num
  rw [e, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (2 : ℝ) ^ N * 16 = 2 ^ (N + 4) := by rw [pow_add]; norm_num
    _ ≤ 2 ^ (4 * 2 ^ K L) := pow_le_pow_right₀ (by norm_num) h
    _ = 1 * 2 ^ (4 * 2 ^ K L) := by ring

/-- **Completeness of the arithmetic half**, with all values in `[1/2, 2]`. -/
theorem stageA_complete {w : List Bool} (hw : w ∈ TermZero) :
    ∃ v : ℕ → ℝ, (∀ i, InRange (v i)) ∧ AllHold v (stageA w) := by
  obtain ⟨t, ht, x0, hx0⟩ := hw
  have hv : valid w = true := (valid_iff w).2 ⟨t, ht⟩
  obtain ⟨hlen, hz, hvar⟩ := token_facts ht
  have hτ : tokens w = (encTerm_tokens w.length t).map TermToken.ofFin := tokens_eq ht
  -- a zero in the ball
  obtain ⟨y, hy, hyb⟩ := exists_zero_le t (by rw [ht]) ⟨x0, hx0⟩
  let xf : ℕ → ℝ := fun i => if h : i < w.length then y ⟨i, h⟩ else 0
  have hxf : ∀ i : Fin w.length, xf i = y i := fun i => by simp [xf, i.2]
  have hrun : rfold xf (tokens w) [] = some [0] := by
    rw [hτ, rfold_tokens xf y hxf t [], hy]
  have hB := ballExp_bound w.length
  -- bounds
  set M : ℝ := 2 ^ (ballExp w.length + w.length) with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hxb : ∀ i, |xf i| ≤ 2 ^ ballExp w.length := by
    intro i
    by_cases h : i < w.length
    · simp only [xf, h, dite_true]; exact hyb _
    · simp only [xf, h, dite_false, abs_zero]; positivity
  have hEM : (2 : ℝ) ^ ballExp w.length ≤ M := pow_le_pow_right₀ (by norm_num) (by omega)
  have hLM : (2 : ℝ) ^ w.length ≤ M := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcM : ∀ z : ℤ, .inl z ∈ (tokens w) → |(z : ℝ)| ≤ M := by
    intro z hzm
    have h1 := hz z hzm
    have : (z.natAbs : ℝ) ≤ 2 ^ w.length := by
      rw [hτ] at hzm
      have := const_bound t (mem_inl hzm)
      rw [ht] at this
      exact_mod_cast this
    have e : |(z : ℝ)| = (z.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e]
    exact this.trans hLM
  have hvM : ∀ i, .inr (.inl i) ∈ (tokens w) → |xf i| ≤ M := fun i _ => (hxb i).trans hEM
  have run := run_bound hM1 hcM hvM
  have h2M : (2 * M) ^ w.length = 2 ^ ((ballExp w.length + w.length + 1) * w.length) := by
    rw [hM, ← pow_succ', ← pow_mul]
  have hsl : ∀ j k, |slots xf (tokens w) j k| ≤ (2 * M) ^ w.length := by
    intro j k
    have h1 : (1 : ℝ) ≤ 2 * M := by linarith
    by_cases hj : j ≤ (tokens w).length
    · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 (rfold_drop_isSome (by rw [hrun]; rfl) j)
      have p := run ((tokens w).length - j) j (by omega) st hst
      have p' : pot st ≤ (2 * M) ^ w.length := p.trans (pow_le_pow_right₀ h1 (by omega))
      unfold slots
      rw [hst, Option.getD_some]
      by_cases hk : k < st.length
      · rw [List.getD_eq_getElem _ _ hk]; exact (abs_le_pot (List.getElem_mem hk)).trans p'
      · rw [List.getD_eq_default _ _ (by omega), abs_zero]; positivity
    · unfold slots
      rw [List.drop_eq_nil_of_le (by omega), rfold_nil]
      simp only [Option.getD_some, List.getD_nil, abs_zero]
      positivity
  have hε : 0 < epsVal w.length := epsVal_pos
  refine ⟨val w.length (tokens w) xf, val_range ?_ ?_ hz ?_, ?_⟩
  · intro j k
    calc epsVal w.length * |slots xf (tokens w) j k| ≤ epsVal w.length * 2 ^ ((ballExp w.length + w.length + 1) * w.length) := by
          rw [← h2M]; exact mul_le_mul_of_nonneg_left (hsl j k) hε.le
      _ ≤ 1 / 16 := eps_mul_pow_le (by nlinarith)
  · intro i
    calc epsVal w.length * |xf i| ≤ epsVal w.length * 2 ^ ballExp w.length := mul_le_mul_of_nonneg_left (hxb i) hε.le
      _ ≤ 1 / 16 := eps_mul_pow_le (by nlinarith)
  · exact eps_mul_pow_le (by nlinarith)
  · rw [stageA, ite_eq_left hv]
    refine atoms_complete ?_ ?_ hrun hlen hz hvar (eps_mul_pow_le (by nlinarith))
    · intro j k
      calc epsVal w.length * |slots xf (tokens w) j k| ≤ epsVal w.length * 2 ^ ((ballExp w.length + w.length + 1) * w.length) := by
            rw [← h2M]; exact mul_le_mul_of_nonneg_left (hsl j k) hε.le
        _ ≤ 1 / 16 := eps_mul_pow_le (by nlinarith)
    · intro i
      calc epsVal w.length * |xf i| ≤ epsVal w.length * 2 ^ ballExp w.length := mul_le_mul_of_nonneg_left (hxb i) hε.le
        _ ≤ 1 / 16 := eps_mul_pow_le (by nlinarith)

end StageA

end Doors.ETR
