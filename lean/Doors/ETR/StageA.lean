import Doors.ETR.Arith
import Doors.ETR.Stack

/-!
# From a term to atoms

The arithmetic half of the reduction. A term word of length `L` becomes a list of atoms that is satisfiable if and
only if the term has a real zero. A real value `x` is stored as `7/8 + ε x`, where `ε = (1/16) ^ (2 ^ K)` is made
by `K` squarings. The atoms follow the stack machine of `Doors.ETR.Stack`: the slots of the stack after each token
are variables, and each token relates the slots before and after it.

The layout of the variables, for a word of length `L`:
* `0, …, 7`: the constants (`constAtoms`);
* `eps i`: the chain `7/8 + (1/16) ^ (2 ^ i)`, each squaring with `61` helpers;
* `xIdx i`: the unknowns, `i < L`;
* `sIdx j k`: slot `k < L + 1` of the stack before token `j ≤ L`;
* `tb j + o`: the helpers of token `j`, `o < BT`;
* `fin`: the helper of the last atom, which asks for the value `0` in slot `0` before the first token.
-/

namespace Doors.ETR

open Cslib.Logic.RealArithmetic

namespace StageA

variable (L : ℕ)

/-- The number of squarings. -/
@[irreducible] def K : ℕ := 12 * (L + 2) ^ 2

/-- The `i`-th member of the chain, `7/8 + (1/16) ^ (2 ^ i)`. -/
def eps (i : ℕ) : ℕ := if i = 0 then 7 else 8 + 62 * (i - 1)

/-- The variable `7/8 + ε`. -/
def E : ℕ := eps (K L)

/-- The first unknown. -/
def baseX : ℕ := 8 + 62 * K L

/-- The unknown `i`. -/
def xIdx (i : ℕ) : ℕ := baseX L + i

/-- The first slot. -/
def baseS : ℕ := baseX L + L

/-- Slot `k` before token `j`. -/
def sIdx (j k : ℕ) : ℕ := baseS L + j * (L + 1) + k

/-- The first helper of the tokens. -/
def baseT : ℕ := baseS L + (L + 1) * (L + 1)

/-- The number of helpers of a token. -/
def BT : ℕ := 5 * L + 129

/-- The first helper of token `j`. -/
def tb (j : ℕ) : ℕ := baseT L + j * BT L

/-- The helper of the last atom. -/
def fin : ℕ := baseT L + L * BT L

/-- The number of variables. -/
def numVars : ℕ := fin L + 1

/-! ### The atoms -/

/-- The chain of squarings. -/
def chain : List Atom := (List.range (K L)).flatMap fun i => smul (eps i) (eps i) (eps (i + 1)) (eps (i + 1) + 1)

/-- Bit `L - i` of `n`: Horner's scheme reads `L + 1` bits from the top. -/
def hbit (n i : ℕ) : Bool := decide (n / 2 ^ (L - i) % 2 = 1)

/-- The partial value of Horner's scheme after `i` bits, with helpers from `h` on. -/
def hv (h i : ℕ) : ℕ := if i = 0 then 5 else h + 4 * (i - 1) + 2

/-- **A constant** `z`, by Horner's scheme, into `out`. -/
def horner (z : ℤ) (h out : ℕ) : List Atom :=
  (List.range (L + 1)).flatMap (fun i => sadd (hv h i) (hv h i) (h + 4 * i) (h + 4 * i + 1) ++
      sadd (h + 4 * i) (if hbit L z.natAbs i then E L else 5) (h + 4 * i + 2) (h + 4 * i + 3)) ++
    if 0 ≤ z then copy (hv h (L + 1)) out (h + 4 * (L + 1)) else neg (hv h (L + 1)) out

/-- The copies of the slots behind a push. -/
def pushCopies (j : ℕ) : List Atom :=
  (List.range L).flatMap fun k => copy (sIdx L (j + 1) k) (sIdx L j (k + 1)) (tb L j + k)

/-- The copies of the slots behind an operation. -/
def opCopies (j : ℕ) : List Atom :=
  (List.range (L - 1)).flatMap fun k => copy (sIdx L (j + 1) (k + 2)) (sIdx L j (k + 1)) (tb L j + k + 1)

/-- **The atoms of token `j`.** -/
def tokenAtoms (j : ℕ) : TermToken → List Atom
  | .inl z => pushCopies L j ++ horner L z (tb L j + (L + 1)) (sIdx L j 0)
  | .inr (.inl i) => pushCopies L j ++ copy (xIdx L i) (sIdx L j 0) (tb L j + (L + 1))
  | .inr (.inr (.inl _)) => opCopies L j ++ sadd (sIdx L (j + 1) 0) (sIdx L (j + 1) 1) (sIdx L j 0) (tb L j + (L + 1))
  | .inr (.inr (.inr _)) => opCopies L j ++
      smul (sIdx L (j + 1) 0) (sIdx L (j + 1) 1) (tb L j + (L + 1)) (tb L j + (L + 1) + 1) ++
      smul (E L) (sIdx L j 0) (tb L j + (L + 1)) (tb L j + (L + 1) + 62)

/-- **All atoms** for the tokens `τ`. -/
def atoms (τ : List TermToken) : List Atom :=
  constAtoms ++ chain L ++ (List.range τ.length).flatMap (fun j => tokenAtoms L j (τ.getD j (.inl 0))) ++
    copy 5 (sIdx L 0 0) (fin L)

/-! ### Soundness -/

variable {L}

theorem chain_sound {v : ℕ → ℝ} (hc : Consts v) (H : AllHold v (chain L)) :
    ∀ i ≤ K L, v (eps i) - 7 / 8 = (1 / 16) ^ (2 ^ i) := by
  intro i
  induction i with
  | zero => intro; simp [eps, hc.2.2.2.2.2.2.2]; norm_num
  | succ i ih =>
    intro hi
    have := smul_sound hc ((allHold_flatMap.1 H) i (List.mem_range.2 (by omega)))
    rw [this, ih (by omega), pow_succ, pow_mul]
    ring

theorem eps_pos : (0 : ℝ) < (1 / 16) ^ (2 ^ K L) := by positivity

theorem horner_sound {v : ℕ → ℝ} {z : ℤ} {h out : ℕ} {ε : ℝ} (hc : Consts v) (hE : v (E L) - 7 / 8 = ε)
    (hz : z.natAbs < 2 ^ (L + 1)) (H : AllHold v (horner L z h out)) : v out - 7 / 8 = ε * z := by
  simp only [horner, allHold_append] at H
  obtain ⟨H1, H2⟩ := H
  have h5 : v 5 = 7 / 8 := hc.2.2.2.2.2.1
  -- the partial values
  have part : ∀ i ≤ L + 1, v (hv h i) - 7 / 8 = ε * (z.natAbs / 2 ^ (L + 1 - i) : ℕ) := by
    intro i
    induction i with
    | zero =>
      intro
      simp only [hv, Nat.sub_zero, Nat.div_eq_of_lt hz]
      simp [h5]
    | succ i ih =>
      intro hi
      have Hi := (allHold_flatMap.1 H1) i (List.mem_range.2 (by omega))
      simp only [allHold_append] at Hi
      have a1 := sadd_sound hc Hi.1
      have a2 := sadd_sound hc Hi.2
      have hvi : hv h (i + 1) = h + 4 * i + 2 := by simp [hv]
      rw [hvi, a2, a1, ih (by omega)]
      have key : z.natAbs / 2 ^ (L + 1 - (i + 1)) = 2 * (z.natAbs / 2 ^ (L + 1 - i)) +
          z.natAbs / 2 ^ (L - i) % 2 := by
        have e1 : L + 1 - (i + 1) = L - i := by omega
        have e2 : L + 1 - i = L - i + 1 := by omega
        rw [e1, e2, pow_succ, ← Nat.div_div_eq_div_mul]
        omega
      rw [key]
      have hb : (if hbit L z.natAbs i then v (E L) else v 5) - 7 / 8 = ε * (z.natAbs / 2 ^ (L - i) % 2 : ℕ) := by
        unfold hbit
        rcases Nat.mod_two_eq_zero_or_one (z.natAbs / 2 ^ (L - i)) with e | e <;> simp [e, hE, h5]
      have hb' : v (if hbit L z.natAbs i then E L else 5) = if hbit L z.natAbs i then v (E L) else v 5 := by
        split <;> rfl
      rw [hb'] at *
      push_cast
      linarith
  have fin := part (L + 1) le_rfl
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at fin
  split at H2
  · rw [copy_sound H2, fin]
    rename_i hz0
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hz0)]
  · rw [neg_sound hc H2, fin]
    rename_i hz0
    rw [Nat.cast_natAbs, abs_of_neg (by push Not at hz0; exact_mod_cast hz0)]
    push_cast
    ring

/-- The scaled slots. -/
noncomputable def sval (L : ℕ) (v : ℕ → ℝ) (ε : ℝ) (j k : ℕ) : ℝ := (v (sIdx L j k) - 7 / 8) / ε

/-- The scaled unknowns. -/
noncomputable def xval (L : ℕ) (v : ℕ → ℝ) (ε : ℝ) (i : ℕ) : ℝ := (v (xIdx L i) - 7 / 8) / ε

theorem pushCopies_sound {v : ℕ → ℝ} {j : ℕ} (H : AllHold v (pushCopies L j)) :
    ∀ k, k + 1 < L + 1 → v (sIdx L j (k + 1)) = v (sIdx L (j + 1) k) := fun k hk =>
  copy_sound ((allHold_flatMap.1 H) k (List.mem_range.2 (by omega)))

theorem opCopies_sound {v : ℕ → ℝ} {j : ℕ} (H : AllHold v (opCopies L j)) :
    ∀ k, 1 ≤ k → k + 1 < L + 1 → v (sIdx L j k) = v (sIdx L (j + 1) (k + 1)) := by
  intro k hk1 hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact copy_sound ((allHold_flatMap.1 H) k (List.mem_range.2 (by omega)))

/-- **Each token relates the scaled slots.** -/
theorem token_sound {v : ℕ → ℝ} {ε : ℝ} (hε : ε ≠ 0) (hc : Consts v) (hE : v (E L) - 7 / 8 = ε) {j : ℕ}
    {t : TermToken} (ht : ∀ z : ℤ, t = .inl z → z.natAbs < 2 ^ (L + 1)) (H : AllHold v (tokenAtoms L j t)) :
    Step (L + 1) (xval L v ε) t (sval L v ε j) (sval L v ε (j + 1)) := by
  have shift : ∀ a b : ℕ, v a = v b → (v a - 7 / 8) / ε = (v b - 7 / 8) / ε := fun a b e => by rw [e]
  rcases t with z | i | u | u <;> simp only [tokenAtoms, allHold_append] at H <;> simp only [Step]
  · refine ⟨?_, fun k hk => shift _ _ (pushCopies_sound H.1 k hk)⟩
    rw [sval, horner_sound hc hE (ht z rfl) H.2]
    field_simp
  · refine ⟨?_, fun k hk => shift _ _ (pushCopies_sound H.1 k hk)⟩
    rw [sval, xval, copy_sound H.2]
  · refine ⟨?_, fun k hk1 hk => shift _ _ (opCopies_sound H.1 k hk1 hk)⟩
    simp only [sval]
    rw [sadd_sound hc H.2]
    field_simp
  · refine ⟨?_, fun k hk1 hk => shift _ _ (opCopies_sound H.1.1 k hk1 hk)⟩
    have p1 := smul_sound hc H.1.2
    have p2 := smul_sound hc H.2
    rw [hE] at p2
    simp only [sval]
    have : ε * (v (sIdx L j 0) - 7 / 8) = (v (sIdx L (j + 1) 0) - 7 / 8) * (v (sIdx L (j + 1) 1) - 7 / 8) := by
      rw [← p2, p1]
    rw [div_mul_div_comm, div_eq_div_iff hε (mul_ne_zero hε hε), ← this]
    ring

/-- **Soundness of the atoms.** If the atoms of the tokens of a term are satisfiable, the term has a zero. -/
theorem atoms_sound {t : Term L} {v : ℕ → ℝ} (hlen : ((encTerm_tokens L t).map TermToken.ofFin).length ≤ L)
    (hz : ∀ z : ℤ, .inl z ∈ (encTerm_tokens L t).map TermToken.ofFin → z.natAbs < 2 ^ (L + 1))
    (H : AllHold v (atoms L ((encTerm_tokens L t).map TermToken.ofFin))) : ∃ y : Fin L → ℝ, t.eval y = 0 := by
  set τ := (encTerm_tokens L t).map TermToken.ofFin with hτ
  simp only [atoms, allHold_append] at H
  obtain ⟨⟨⟨H0, H1⟩, H2⟩, H3⟩ := H
  have hc := consts_of_allHold H0
  set ε : ℝ := (1 / 16) ^ (2 ^ K L)
  have hE : v (E L) - 7 / 8 = ε := chain_sound hc H1 (K L) le_rfl
  have hε : ε ≠ 0 := eps_pos.ne'
  have steps : ∀ j (hj : j < τ.length), Step (L + 1) (xval L v ε) τ[j] (sval L v ε j) (sval L v ε (j + 1)) := by
    intro j hj
    have := (allHold_flatMap.1 H2) j (List.mem_range.2 hj)
    rw [List.getD_eq_getElem _ _ hj] at this
    exact token_sound hε hc hE (fun z e => hz z (e ▸ List.getElem_mem hj)) this
  have run := run_sound (by omega) steps τ.length 0 (by omega) [t.eval fun i => xval L v ε i]
    (by rw [List.drop_zero, hτ]; exact rfold_tokens _ _ (fun i => rfl) t [])
  have h00 := run.2 0 (by simp)
  simp only [List.getElem_cons_zero] at h00
  refine ⟨fun i => xval L v ε i, ?_⟩
  rw [← h00, sval, copy_sound H3, hc.2.2.2.2.2.1]
  simp

end StageA

end Doors.ETR
