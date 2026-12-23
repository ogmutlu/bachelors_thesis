import Doors.ETR.Bound

/-!
# Completeness of the arithmetic half

From a zero of the term, every variable gets a value in `[1/2, 2]` and all atoms hold. The value of a variable is
read off from its place in the layout of `Doors.ETR.StageA`.
-/

namespace Doors.ETR

open Cslib.Logic.RealArithmetic

namespace StageA

/-- `ε`. -/
noncomputable def epsVal (L : ℕ) : ℝ := (1 / 16) ^ (2 ^ K L)

/-- Member `i` of the chain, minus `7/8`. -/
noncomputable def cv (i : ℕ) : ℝ := (1 / 16) ^ (2 ^ i)

/-- The partial value of Horner's scheme after `i` bits of `n`. -/
def hp (L n i : ℕ) : ℕ := n / 2 ^ (L + 1 - i)

/-- The helpers of Horner's scheme. -/
noncomputable def hornerVal (L : ℕ) (ε : ℝ) (z : ℤ) (r : ℕ) : ℝ :=
  if r < 4 * (L + 1) then
    (if r % 4 = 0 then 7 / 8 + 2 * ε * hp L z.natAbs (r / 4)
    else if r % 4 = 1 then 7 / 4 + 2 * ε * hp L z.natAbs (r / 4)
    else if r % 4 = 2 then 7 / 8 + ε * hp L z.natAbs (r / 4 + 1)
    else 7 / 4 + ε * hp L z.natAbs (r / 4 + 1))
  else if r = 4 * (L + 1) then 1 / (7 / 8 + ε * z.natAbs) else 1

/-- The helpers of token `j`. -/
noncomputable def tokVal (L : ℕ) (τ : List TermToken) (x : ℕ → ℝ) (j o : ℕ) : ℝ :=
  match τ.getD j (.inl 0) with
  | .inl z => if o < L + 1 then 1 / (7 / 8 + epsVal L * slots x τ (j + 1) o)
      else hornerVal L (epsVal L) z (o - (L + 1))
  | .inr (.inl i) => if o < L + 1 then 1 / (7 / 8 + epsVal L * slots x τ (j + 1) o)
      else if o = L + 1 then 1 / (7 / 8 + epsVal L * x i) else 1
  | .inr (.inr (.inl _)) => if o < L + 1 then 1 / (7 / 8 + epsVal L * slots x τ (j + 1) (o + 1))
      else if o = L + 1 then 7 / 4 + epsVal L * (slots x τ (j + 1) 0 + slots x τ (j + 1) 1) else 1
  | .inr (.inr (.inr _)) => if o < L + 1 then 1 / (7 / 8 + epsVal L * slots x τ (j + 1) (o + 1))
      else if o = L + 1 then 7 / 8 + epsVal L * slots x τ (j + 1) 0 * (epsVal L * slots x τ (j + 1) 1)
      else if o ≤ L + 62 then
        (smulVals (epsVal L * slots x τ (j + 1) 0) (epsVal L * slots x τ (j + 1) 1)).getD (o - (L + 2)) 0
      else if o ≤ L + 123 then (smulVals (epsVal L) (epsVal L * slots x τ j 0)).getD (o - (L + 63)) 0
      else 1

/-- The constants. -/
noncomputable def constVals : List ℝ := [1, 1 / 2, 3 / 2, 3 / 4, 7 / 4, 7 / 8, 15 / 8, 15 / 16]

/-- **The values of all variables.** -/
noncomputable def val (L : ℕ) (τ : List TermToken) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < 8 then constVals.getD i 0
  else if i < baseX L then
    (if (i - 8) % 62 = 0 then 7 / 8 + cv ((i - 8) / 62 + 1)
    else (smulVals (cv ((i - 8) / 62)) (cv ((i - 8) / 62))).getD ((i - 8) % 62 - 1) 0)
  else if i < baseS L then 7 / 8 + epsVal L * x (i - baseX L)
  else if i < baseT L then 7 / 8 + epsVal L * slots x τ ((i - baseS L) / (L + 1)) ((i - baseS L) % (L + 1))
  else if i < fin L then tokVal L τ x ((i - baseT L) / BT L) ((i - baseT L) % BT L)
  else if i = fin L then 8 / 7 else 1

/-! ### Reading values -/

theorem dec {a b c : ℕ} (hc : c < b) : (a * b + c) / b = a ∧ (a * b + c) % b = c := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

variable {L : ℕ} {τ : List TermToken} {x : ℕ → ℝ}

theorem bases (L : ℕ) : 8 ≤ baseX L ∧ baseX L + L = baseS L ∧ baseS L + (L + 1) * (L + 1) = baseT L ∧
    baseT L + L * BT L = fin L := by
  unfold fin baseT baseS baseX; omega

theorem consts_val : Consts (val L τ x) := by
  simp [Consts, val, constVals]

theorem val_eps {i : ℕ} (hi : i ≤ K L) : val L τ x (eps i) = 7 / 8 + cv i := by
  obtain ⟨b1, -⟩ := bases L
  rcases i with _ | i
  · simp [eps, val, constVals, cv]; norm_num
  · have e : eps (i + 1) = 8 + 62 * i := by simp [eps]
    have h2 : 8 + 62 * i < baseX L := by unfold baseX; omega
    rw [e, val, ite_eq_right (by omega), ite_eq_left h2]
    have : 8 + 62 * i - 8 = i * 62 + 0 := by omega
    rw [this, (dec (by norm_num : 0 < 62)).1, (dec (by norm_num : 0 < 62)).2, ite_eq_left rfl]

theorem val_chain {i q : ℕ} (hi : i < K L) (hq : q < 61) :
    val L τ x (eps (i + 1) + 1 + q) = (smulVals (cv i) (cv i)).getD q 0 := by
  have e : eps (i + 1) = 8 + 62 * i := by simp [eps]
  have h2 : 8 + 62 * i + 1 + q < baseX L := by unfold baseX; omega
  rw [e, val, ite_eq_right (by omega), ite_eq_left h2]
  have : 8 + 62 * i + 1 + q - 8 = i * 62 + (q + 1) := by omega
  rw [this, (dec (by omega : q + 1 < 62)).1, (dec (by omega : q + 1 < 62)).2, ite_eq_right (by omega)]
  rfl

theorem val_x {i : ℕ} (hi : i < L) : val L τ x (xIdx L i) = 7 / 8 + epsVal L * x i := by
  obtain ⟨b1, b2, -⟩ := bases L
  rw [xIdx, val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem val_s {j k : ℕ} (hj : j ≤ L) (hk : k < L + 1) :
    val L τ x (sIdx L j k) = 7 / 8 + epsVal L * slots x τ j k := by
  obtain ⟨b1, b2, b3, -⟩ := bases L
  have h1 : j * (L + 1) + k < (L + 1) * (L + 1) := by
    have := Nat.mul_le_mul_right (L + 1) (show j + 1 ≤ L + 1 by omega)
    rw [Nat.succ_mul] at this; omega
  rw [sIdx, val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have : baseS L + j * (L + 1) + k - baseS L = j * (L + 1) + k := by omega
  rw [this, (dec hk).1, (dec hk).2]

theorem val_tok {j o : ℕ} (hj : j < L) (ho : o < BT L) : val L τ x (tb L j + o) = tokVal L τ x j o := by
  obtain ⟨b1, b2, b3, b4⟩ := bases L
  have h1 : j * BT L + o < L * BT L := by
    have := Nat.mul_le_mul_right (BT L) (show j + 1 ≤ L by omega)
    rw [Nat.succ_mul] at this; omega
  rw [tb, val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have : baseT L + j * BT L + o - baseT L = j * BT L + o := by omega
  rw [this, (dec ho).1, (dec ho).2]

theorem val_fin : val L τ x (fin L) = 8 / 7 := by
  obtain ⟨b1, b2, b3, b4⟩ := bases L
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]

/-! ### Small numbers -/

theorem epsVal_pos : 0 < epsVal L := pow_pos (by norm_num) _

theorem cv_pos (i : ℕ) : 0 < cv i := pow_pos (by norm_num) _

theorem cv_le (i : ℕ) : cv i ≤ 1 / 16 := by
  unfold cv
  exact pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero _ (by norm_num))

theorem epsVal_eq : epsVal L = cv (K L) := rfl

theorem inRange_of_abs {a : ℝ} (h : |a| ≤ 1 / 8) : InRange (7 / 8 + a) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

theorem inRange_of_abs' {a : ℝ} (h : |a| ≤ 1 / 8) : InRange (7 / 4 + a) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

theorem small_of_abs {a : ℝ} (h : |a| ≤ 1 / 8) : Small (7 / 8 + a) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

theorem pos_of_abs {a : ℝ} (h : |a| ≤ 1 / 8) : 7 / 8 + a ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  intro e; linarith

theorem hp_zero {n : ℕ} (h : n < 2 ^ (L + 1)) : hp L n 0 = 0 := by
  simp [hp, Nat.div_eq_of_lt h]

theorem hp_succ (n : ℕ) {i : ℕ} (hi : i ≤ L) : hp L n (i + 1) = 2 * hp L n i + n / 2 ^ (L - i) % 2 := by
  unfold hp
  have e1 : L + 1 - (i + 1) = L - i := by omega
  have e2 : L + 1 - i = L - i + 1 := by omega
  rw [e1, e2, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem hp_last (n : ℕ) : hp L n (L + 1) = n := by simp [hp]

theorem hp_le (n i : ℕ) : hp L n i ≤ n := Nat.div_le_self _ _

/-! ### The atoms hold -/

section

variable (hsmall : ∀ j k, epsVal L * |slots x τ j k| ≤ 1 / 16) (hxs : ∀ i, epsVal L * |x i| ≤ 1 / 16)

include hsmall in
theorem sl_small (j k : ℕ) : |epsVal L * slots x τ j k| ≤ 1 / 16 := by
  rw [abs_mul, abs_of_pos (epsVal_pos (L := L))]; exact hsmall j k

include hxs in
theorem x_small (i : ℕ) : |epsVal L * x i| ≤ 1 / 16 := by
  rw [abs_mul, abs_of_pos (epsVal_pos (L := L))]; exact hxs i

theorem horner_complete {z : ℤ} (hz : z.natAbs < 2 ^ (L + 1)) (hzs : epsVal L * 2 ^ (L + 1) ≤ 1 / 16)
    {h out : ℕ} (hval : ∀ r ≤ 4 * (L + 1), val L τ x (h + r) = hornerVal L (epsVal L) z r)
    (hout : val L τ x out = 7 / 8 + epsVal L * z) : AllHold (val L τ x) (horner L z h out) := by
  have hc : Consts (val L τ x) := consts_val
  set ε := epsVal L with hε
  set n := z.natAbs
  have hεp : 0 < ε := epsVal_pos (L := L)
  have hpv : ∀ i ≤ L + 1, val L τ x (hv h i) = 7 / 8 + ε * hp L n i := by
    intro i hi
    rcases i with _ | i
    · simp [StageA.hv, hc.2.2.2.2.2.1, hp_zero hz]
    · have e : StageA.hv h (i + 1) = h + (4 * i + 2) := by simp [StageA.hv]; omega
      rw [e, hval _ (by omega), hornerVal, ite_eq_left (by omega)]
      simp only [show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 2) / 4 = i by omega]
      norm_num
      exact Or.inl rfl
  have hb : ∀ i ≤ L, val L τ x (if hbit L n i then E L else 5) = 7 / 8 + ε * (n / 2 ^ (L - i) % 2 : ℕ) := by
    intro i _
    unfold hbit
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (L - i)) with e | e
    · simp [e, hc.2.2.2.2.2.1]
    · simp only [e, decide_true, ite_true, Nat.cast_one, mul_one]
      rw [E, val_eps le_rfl, hε, epsVal_eq]
  have hq : ∀ i ≤ L, ∀ q < 4, val L τ x (h + 4 * i + q) = hornerVal L ε z (4 * i + q) := fun i hi q hq => by
    rw [Nat.add_assoc]; exact hval _ (by omega)
  simp only [horner, allHold_append, allHold_flatMap, List.mem_range]
  refine ⟨fun i hi => ?_, ?_⟩
  · have v0 := hq i (by omega) 0 (by omega)
    have v1 := hq i (by omega) 1 (by omega)
    have v2 := hq i (by omega) 2 (by omega)
    have v3 := hq i (by omega) 3 (by omega)
    simp only [Nat.add_zero, hornerVal, ite_eq_left (show 4 * i < 4 * (L + 1) by omega),
      ite_eq_left (show 4 * i + 1 < 4 * (L + 1) by omega), ite_eq_left (show 4 * i + 2 < 4 * (L + 1) by omega),
      ite_eq_left (show 4 * i + 3 < 4 * (L + 1) by omega), show 4 * i % 4 = 0 by omega, show 4 * i / 4 = i by omega,
      show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 1) / 4 = i by omega, show (4 * i + 2) % 4 = 2 by omega,
      show (4 * i + 2) / 4 = i by omega, show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega,
      ite_true, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ite_false] at v0 v1 v2 v3
    have p1 := hpv i (by omega)
    have bb := hb i (by omega)
    have hs : (hp L n (i + 1) : ℝ) = 2 * hp L n i + (n / 2 ^ (L - i) % 2 : ℕ) := by
      rw [hp_succ n (show i ≤ L by omega)]; push_cast; ring
    refine ⟨sadd_complete hc ?_ ?_, sadd_complete hc ?_ ?_⟩
    · rw [v0, p1]; ring
    · rw [v1, p1]; ring
    · rw [v2, v0, bb, hs]; ring
    · rw [v3, v0, bb, hs]; ring
  · have hl := hpv (L + 1) le_rfl
    rw [hp_last] at hl
    have hn : (n : ℝ) < 2 ^ (L + 1) := by exact_mod_cast hz
    have hsm : |ε * n| ≤ 1 / 8 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    split
    · rename_i hz0
      have zn : (n : ℝ) = z := by
        rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hz0)]
      refine copy_complete (by rw [hout, hl, zn]) (by rw [hl]; exact pos_of_abs hsm) ?_
      rw [hval _ le_rfl, hl, hornerVal, ite_eq_right (by omega), ite_eq_left rfl]
    · rename_i hz0
      refine neg_complete hc ?_
      rw [hout, hl, Nat.cast_natAbs, abs_of_neg (by push Not at hz0; exact_mod_cast hz0)]
      push_cast; ring

include hsmall hxs in
/-- **Each token's atoms hold.** -/
theorem token_complete (hrun : (rfold x τ []).isSome) (hlen : τ.length ≤ L)
    (hz : ∀ z : ℤ, .inl z ∈ τ → z.natAbs < 2 ^ (L + 1)) (hvar : ∀ i, .inr (.inl i) ∈ τ → i < L)
    (hzs : epsVal L * 2 ^ (L + 1) ≤ 1 / 16) {j : ℕ} (hj : j < τ.length) :
    AllHold (val L τ x) (tokenAtoms L j τ[j]) := by
  have step := run_complete (W := L + 1) hrun j hj
  have hgd : τ.getD j (.inl 0) = τ[j] := List.getD_eq_getElem _ _ hj
  have hjL : j < L := by omega
  have hc : Consts (val L τ x) := consts_val
  have sm : ∀ j k, |epsVal L * slots x τ j k| ≤ 1 / 8 := fun j k => (sl_small hsmall j k).trans (by norm_num)
  have vS : ∀ j' ≤ L, ∀ k < L + 1, val L τ x (sIdx L j' k) = 7 / 8 + epsVal L * slots x τ j' k :=
    fun _ h _ h' => val_s h h'
  have vT : ∀ o < BT L, val L τ x (tb L j + o) = tokVal L τ x j o := fun o h => val_tok hjL h
  have hBT : L + 124 < BT L := by unfold BT; omega
  have mem := List.getElem_mem hj
  have pushC : (∀ k, k + 1 < L + 1 → slots x τ j (k + 1) = slots x τ (j + 1) k) →
      (∀ k < L + 1, tokVal L τ x j k = 1 / (7 / 8 + epsVal L * slots x τ (j + 1) k)) →
      AllHold (val L τ x) (pushCopies L j) := by
    intro h1 h2
    simp only [pushCopies, allHold_flatMap, List.mem_range]
    intro k hk
    refine copy_complete ?_ ?_ ?_
    · rw [vS j hjL.le (k + 1) (by omega), vS (j + 1) (by omega) k (by omega), h1 k (by omega)]
    · rw [vS (j + 1) (by omega) k (by omega)]; exact pos_of_abs (sm _ _)
    · rw [vT k (by omega), vS (j + 1) (by omega) k (by omega), h2 k (by omega)]
  have opC : (∀ k, 1 ≤ k → k + 1 < L + 1 → slots x τ j k = slots x τ (j + 1) (k + 1)) →
      (∀ k < L + 1, tokVal L τ x j k = 1 / (7 / 8 + epsVal L * slots x τ (j + 1) (k + 1))) →
      AllHold (val L τ x) (opCopies L j) := by
    intro h1 h2
    simp only [opCopies, allHold_flatMap, List.mem_range]
    intro k hk
    refine copy_complete ?_ ?_ ?_
    · rw [vS j hjL.le (k + 1) (by omega), vS (j + 1) (by omega) (k + 2) (by omega), h1 (k + 1) (by omega) (by omega)]
    · rw [vS (j + 1) (by omega) (k + 2) (by omega)]; exact pos_of_abs (sm _ _)
    · rw [Nat.add_assoc, vT (k + 1) (by omega), vS (j + 1) (by omega) (k + 2) (by omega),
        h2 (k + 1) (by omega)]
  rcases ht : τ[j] with z | i | u | u <;> rw [ht] at step mem hgd <;> simp only [Step] at step <;>
    simp only [tokenAtoms, allHold_append]
  · -- a constant
    refine ⟨pushC step.2 fun k hk => ?_, horner_complete (hz z mem) hzs (fun r hr => ?_) ?_⟩
    · simp only [tokVal, hgd, ite_eq_left hk]
    · rw [Nat.add_assoc, vT _ (by unfold BT; omega)]
      simp only [tokVal, hgd, ite_eq_right (show ¬ (L + 1 + r < L + 1) by omega), Nat.add_sub_cancel_left]
    · rw [vS j hjL.le 0 (by omega), step.1]
  · -- a variable
    have hx := val_x (L := L) (τ := τ) (x := x) (hvar i mem)
    have xs : |epsVal L * x i| ≤ 1 / 8 := (x_small hxs i).trans (by norm_num)
    refine ⟨pushC step.2 fun k hk => ?_, copy_complete ?_ ?_ ?_⟩
    · simp only [tokVal, hgd, ite_eq_left hk]
    · rw [vS j hjL.le 0 (by omega), hx, step.1]
    · rw [hx]; exact pos_of_abs xs
    · rw [vT _ (by omega), hx]
      simp only [tokVal, hgd, lt_irrefl, ite_false, ite_true]
  · -- a sum
    refine ⟨opC step.2 fun k hk => ?_, sadd_complete hc ?_ ?_⟩
    · simp only [tokVal, hgd, ite_eq_left hk]
    · rw [vS j hjL.le 0 (by omega), vS (j + 1) (by omega) 0 (by omega), vS (j + 1) (by omega) 1 (by omega), step.1]
      ring
    · rw [vT _ (by omega), vS (j + 1) (by omega) 0 (by omega), vS (j + 1) (by omega) 1 (by omega)]
      simp only [tokVal, hgd, lt_irrefl, ite_false, ite_true]
      ring
  · -- a product
    have s0 := vS (j + 1) (by omega) 0 (by omega)
    have s1 := vS (j + 1) (by omega) 1 (by omega)
    have sj := vS j hjL.le 0 (by omega)
    have vE : val L τ x (E L) = 7 / 8 + epsVal L := by rw [E, val_eps le_rfl, epsVal_eq]
    have hP : val L τ x (tb L j + (L + 1)) = 7 / 8 + epsVal L * slots x τ (j + 1) 0 * (epsVal L * slots x τ (j + 1) 1) := by
      rw [vT _ (by omega)]
      simp only [tokVal, hgd, lt_irrefl, ite_false, ite_true]
    refine ⟨⟨opC step.2 fun k hk => ?_, smul_complete hc ?_ ?_ ?_ fun q hq => ?_⟩,
      smul_complete hc ?_ ?_ ?_ fun q hq => ?_⟩
    · simp only [tokVal, hgd, ite_eq_left hk]
    · rw [s0]; exact small_of_abs (sm _ _)
    · rw [s1]; exact small_of_abs (sm _ _)
    · rw [hP, s0, s1]; ring
    · rw [show tb L j + (L + 1) + 1 + q = tb L j + (L + 2 + q) by ring, vT _ (by omega), s0, s1]
      simp only [tokVal, hgd, ite_eq_right (show ¬ (L + 2 + q < L + 1) by omega),
        ite_eq_right (show ¬ (L + 2 + q = L + 1) by omega), ite_eq_left (show L + 2 + q ≤ L + 62 by omega),
        show L + 2 + q - (L + 2) = q by omega]
      ring_nf
    · rw [vE]; exact small_of_abs (by rw [abs_of_pos (epsVal_pos (L := L))]; exact (cv_le _).trans (by norm_num))
    · rw [sj]; exact small_of_abs (sm _ _)
    · rw [hP, vE, sj, step.1]; ring
    · rw [show tb L j + (L + 1) + 62 + q = tb L j + (L + 63 + q) by ring, vT _ (by omega), vE, sj]
      simp only [tokVal, hgd, ite_eq_right (show ¬ (L + 63 + q < L + 1) by omega),
        ite_eq_right (show ¬ (L + 63 + q = L + 1) by omega), ite_eq_right (show ¬ (L + 63 + q ≤ L + 62) by omega),
        ite_eq_left (show L + 63 + q ≤ L + 123 by omega), show L + 63 + q - (L + 63) = q by omega]
      ring_nf

include hsmall hxs in
/-- **Completeness of the atoms.** -/
theorem atoms_complete (hrun : rfold x τ [] = some [0]) (hlen : τ.length ≤ L)
    (hz : ∀ z : ℤ, .inl z ∈ τ → z.natAbs < 2 ^ (L + 1)) (hvar : ∀ i, .inr (.inl i) ∈ τ → i < L)
    (hzs : epsVal L * 2 ^ (L + 1) ≤ 1 / 16) : AllHold (val L τ x) (atoms L τ) := by
  have hc : Consts (val L τ x) := consts_val
  simp only [atoms, allHold_append]
  refine ⟨⟨⟨allHold_constAtoms hc, ?_⟩, ?_⟩, ?_⟩
  · simp only [chain, allHold_flatMap, List.mem_range]
    intro i hi
    have e1 := val_eps (L := L) (τ := τ) (x := x) (show i ≤ K L by omega)
    have e2 := val_eps (L := L) (τ := τ) (x := x) (show i + 1 ≤ K L by omega)
    have sm : Small (val L τ x (eps i)) := by
      rw [e1]; exact small_of_abs (by rw [abs_of_pos (cv_pos i)]; exact (cv_le i).trans (by norm_num))
    refine smul_complete hc sm sm ?_ fun q hq => ?_
    · rw [e1, e2, cv, cv, pow_succ, pow_mul]; ring
    · rw [val_chain hi hq, e1]; ring_nf
  · rw [allHold_flatMap]
    intro j hj
    have hj := List.mem_range.1 hj
    rw [List.getD_eq_getElem _ _ hj]
    exact token_complete hsmall hxs (by rw [hrun]; rfl) hlen hz hvar hzs hj
  · have h00 : slots x τ 0 0 = 0 := by simp [slots, hrun]
    have v5 : val L τ x 5 = 7 / 8 := hc.2.2.2.2.2.1
    refine copy_complete ?_ ?_ ?_
    · rw [val_s (Nat.zero_le _) (by omega), h00, v5]; ring
    · rw [v5]; norm_num
    · rw [val_fin, v5]; norm_num

/-! ### Ranges -/

theorem small_bounds {a : ℝ} (h : |a| ≤ 1 / 8) : -1 / 8 ≤ a ∧ a ≤ 1 / 8 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

theorem getD_range {l : List ℝ} (h : ∀ w ∈ l, InRange w) {i : ℕ} (hi : i < l.length) : InRange (l.getD i 0) := by
  rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)

theorem hornerVal_range {z : ℤ} (hz : z.natAbs < 2 ^ (L + 1)) (hzs : epsVal L * 2 ^ (L + 1) ≤ 1 / 16) (r : ℕ) :
    InRange (hornerVal L (epsVal L) z r) := by
  have hεp : 0 < epsVal L := epsVal_pos (L := L)
  have hn : (z.natAbs : ℝ) < 2 ^ (L + 1) := by exact_mod_cast hz
  have hb : ∀ i, |epsVal L * (hp L z.natAbs i : ℝ)| ≤ 1 / 16 := by
    intro i
    have : (hp L z.natAbs i : ℝ) ≤ z.natAbs := by exact_mod_cast hp_le _ i
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hb2 : ∀ i, |2 * epsVal L * (hp L z.natAbs i : ℝ)| ≤ 1 / 8 := by
    intro i
    have := hb i
    rw [mul_assoc, abs_mul, abs_two]; linarith
  unfold hornerVal
  split_ifs
  · exact inRange_of_abs (hb2 _)
  · exact inRange_of_abs' (hb2 _)
  · exact inRange_of_abs ((hb _).trans (by norm_num))
  · exact inRange_of_abs' ((hb _).trans (by norm_num))
  · refine inRange_inv (inRange_of_abs ?_)
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · constructor <;> norm_num

include hsmall hxs in
theorem tokVal_range (hz : ∀ z : ℤ, .inl z ∈ τ → z.natAbs < 2 ^ (L + 1)) (hzs : epsVal L * 2 ^ (L + 1) ≤ 1 / 16)
    (j o : ℕ) : InRange (tokVal L τ x j o) := by
  have sm : ∀ j k, |epsVal L * slots x τ j k| ≤ 1 / 8 := fun j k => (sl_small hsmall j k).trans (by norm_num)
  have xs : ∀ i, |epsVal L * x i| ≤ 1 / 8 := fun i => (x_small hxs i).trans (by norm_num)
  have zgd : ∀ z : ℤ, τ.getD j (.inl 0) = .inl z → z.natAbs < 2 ^ (L + 1) := by
    intro z hz'
    by_cases hj : j < τ.length
    · rw [List.getD_eq_getElem _ _ hj] at hz'; exact hz z (hz' ▸ List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)] at hz'; cases hz'; simp
  have e16 : |epsVal L| ≤ 1 / 8 := by
    rw [abs_of_pos (epsVal_pos (L := L)), epsVal_eq]; exact (cv_le _).trans (by norm_num)
  unfold tokVal
  rcases e : τ.getD j (.inl 0) with z | i | u | u <;> simp only
  · split
    · exact inRange_inv (inRange_of_abs (sm _ _))
    · exact hornerVal_range (zgd z e) hzs _
  · split_ifs
    · exact inRange_inv (inRange_of_abs (sm _ _))
    · exact inRange_inv (inRange_of_abs (xs _))
    · constructor <;> norm_num
  · split_ifs
    · exact inRange_inv (inRange_of_abs (sm _ _))
    · refine inRange_of_abs' ?_
      rw [mul_add]
      exact (abs_add_le _ _).trans (by linarith [sl_small hsmall (j + 1) 0, sl_small hsmall (j + 1) 1])
    · constructor <;> norm_num
  · have a0 := sl_small hsmall (j + 1) 0
    have a1 := sl_small hsmall (j + 1) 1
    have aj := sl_small hsmall j 0
    split_ifs with h1 h2 h3 h4
    · exact inRange_inv (inRange_of_abs (sm _ _))
    · refine inRange_of_abs ?_
      rw [abs_mul]
      nlinarith [abs_nonneg (epsVal L * slots x τ (j + 1) 0), abs_nonneg (epsVal L * slots x τ (j + 1) 1)]
    · refine getD_range (smulVals_range (small_bounds (a0.trans (by norm_num)))
        (small_bounds (a1.trans (by norm_num)))) ?_
      simp; omega
    · refine getD_range (smulVals_range (small_bounds e16) (small_bounds (aj.trans (by norm_num)))) ?_
      simp; omega
    · constructor <;> norm_num

include hsmall hxs in
/-- **Every value lies in `[1/2, 2]`.** -/
theorem val_range (hz : ∀ z : ℤ, .inl z ∈ τ → z.natAbs < 2 ^ (L + 1)) (hzs : epsVal L * 2 ^ (L + 1) ≤ 1 / 16)
    (i : ℕ) : InRange (val L τ x i) := by
  unfold val
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · interval_cases i <;> simp [constVals, InRange] <;> norm_num
  · exact inRange_of_abs (by rw [abs_of_pos (cv_pos _)]; exact (cv_le _).trans (by norm_num))
  · have c := cv_le ((i - 8) / 62)
    have c0 := cv_pos ((i - 8) / 62)
    refine getD_range (smulVals_range ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) ?_
    simp
    have := Nat.mod_lt (i - 8) (show 62 > 0 by norm_num)
    omega
  · exact inRange_of_abs ((x_small hxs _).trans (by norm_num))
  · exact inRange_of_abs ((sl_small hsmall _ _).trans (by norm_num))
  · exact tokVal_range hsmall hxs hz hzs _ _
  · constructor <;> norm_num
  · constructor <;> norm_num

end

end StageA

end Doors.ETR
