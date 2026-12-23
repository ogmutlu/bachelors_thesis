import Doors.ETR.StageA

/-!
# Explicit bounds for the arithmetic half

The squarings make `ε = (1/16) ^ (2 ^ K)` with `K = 12 (L + 2) ^ 2`; this is small enough for the ball of
`Doors.ETR.Ball`, and the constants of a term word of length `L` are below `2 ^ L`.
-/

namespace Doors.ETR

open Cslib.Logic.RealArithmetic MvPolynomial.CriticalSystem MvPolynomial.PurePower

theorem size_le_self (x : ℕ) : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

/-- **The exponent of the ball is small enough.** -/
theorem ballExp_bound (L : ℕ) : (ballExp L + L + 2) * (L + 1) + 5 ≤ 4 * 2 ^ StageA.K L := by
  set Q := 2 ^ (2 * (L + 2) ^ 2) with hQ
  have hK : 2 ^ StageA.K L = Q ^ 6 := by
    rw [hQ, ← pow_mul, StageA.K]; ring_nf
  have pQ : ∀ e, e ≤ 2 * (L + 2) ^ 2 → 2 ^ e ≤ Q := fun e he => Nat.pow_le_pow_right (by norm_num) he
  have hs : 2 * (L + 2) ^ 2 = 2 * L ^ 2 + 8 * L + 8 := by ring
  have hm : (2 * L + 1) * L = 2 * L ^ 2 + L := by ring
  have hQ8 : 8 ≤ Q := by
    have := pQ 3 (by linarith [Nat.zero_le (L ^ 2), hs, hm])
    simpa using this
  have hL : 4 * L + 4 ≤ Q := by
    have h1 : 4 * L + 4 < 2 ^ (4 * L + 4) := Nat.lt_two_pow_self
    have h2 := pQ (4 * L + 4) (by linarith [Nat.zero_le (L ^ 2), hs, hm])
    omega
  have hell : 2 * L + 1 < 2 ^ (2 * L + 1) := Nat.lt_two_pow_self
  have hD : (2 * L + 1) ^ L ≤ 2 ^ ((2 * L + 1) * L) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hell.le L
  have hsq : 2 * L ^ 2 + 1 < 2 ^ (2 * L ^ 2 + 1) := Nat.lt_two_pow_self
  have hB : (2 * L + 1) ^ L * 1 + L * (2 * L + 1 - 1) + 1 ≤ Q := by
    have e1 : L * (2 * L + 1 - 1) = 2 * L ^ 2 := by rw [Nat.add_sub_cancel]; ring
    rw [e1, Nat.mul_one]
    have a1 := pQ ((2 * L + 1) * L) (by linarith [Nat.zero_le (L ^ 2), hs, hm])
    have a2 := pQ (2 * L ^ 2 + 1) (by linarith [Nat.zero_le (L ^ 2), hs, hm])
    have a3 : 2 ^ ((2 * L + 1) * L) + 2 ^ (2 * L ^ 2 + 1) ≤ 2 ^ ((2 * L + 1) * L + 1 + 1) := by
      have b1 : 2 ^ ((2 * L + 1) * L) ≤ 2 ^ ((2 * L + 1) * L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have b2 : 2 ^ (2 * L ^ 2 + 1) ≤ 2 ^ ((2 * L + 1) * L + 1) := Nat.pow_le_pow_right (by norm_num) (by linarith [Nat.zero_le (L ^ 2), hs, hm])
      rw [pow_succ 2 ((2 * L + 1) * L + 1)]
      omega
    have a4 := pQ ((2 * L + 1) * L + 1 + 1) (by linarith [Nat.zero_le (L ^ 2), hs, hm])
    omega
  have hDQ : (2 * L + 1) ^ L + 1 ≤ Q := by
    have : (2 * L + 1) ^ L * 1 ≤ (2 * L + 1) ^ L * 1 + L * (2 * L + 1 - 1) := Nat.le_add_right _ _
    omega
  -- the exponent
  have hE : parametricCoordinateCoeffNormExponent L (2 * L + 1) (2 * L) ≤ Q ^ 4 := by
    simp only [parametricCoordinateCoeffNormExponent, multiplicationMatrixCharpolyCoeffNormExponent]
    set D := (2 * L + 1) ^ L
    set B := D * 1 + L * (2 * L + 1 - 1)
    have s1 : (D + 1).size ≤ Q := (size_le_self _).trans hDQ
    have s2 : (B + 1).size ≤ Q := (size_le_self _).trans hB
    have s3 : L.size ≤ L := size_le_self _
    have s4 : (2 * L + 1).size ≤ 2 * L + 1 := size_le_self _
    have hBQ : B ≤ Q := by omega
    have hDQ' : D ≤ Q := by omega
    have hbr : (2 * L + 1).size + 2 * L + 1 ≤ Q := by omega
    have t1 : (B + 1).size * L ≤ Q * Q := Nat.mul_le_mul s2 (by omega)
    have t2 : (L.size + (2 * L + 1).size + ((2 * L + 1).size + 2 * L + 1)) * L ≤ (3 * Q) * Q :=
      Nat.mul_le_mul (by omega) (by omega)
    have t3 : ((2 * L + 1).size + 2 * L) * B ≤ Q * Q := Nat.mul_le_mul (by omega) hBQ
    have t4 : ((B + 1).size * L + (L.size + (2 * L + 1).size + ((2 * L + 1).size + 2 * L + 1)) * L +
        ((2 * L + 1).size + 2 * L) * B + 0) * D ≤ (5 * (Q * Q)) * Q := Nat.mul_le_mul (by linarith [Nat.zero_le (L ^ 2), hs, hm]) hDQ'
    have q3 : 5 * (Q * Q) * Q = 5 * Q ^ 3 := by ring
    have q4 : 8 * Q ^ 3 ≤ Q ^ 4 := by
      calc 8 * Q ^ 3 ≤ Q * Q ^ 3 := Nat.mul_le_mul_right _ hQ8
        _ = Q ^ 4 := by ring
    have q1 : Q ≤ Q ^ 3 := Nat.le_self_pow (by norm_num) Q
    omega
  have hb : ballExp L ≤ Q ^ 4 + 1 := by unfold ballExp; omega
  rw [hK]
  have h4 : (ballExp L + L + 2) * (L + 1) ≤ (Q ^ 4 + Q + 3) * Q := Nat.mul_le_mul (by omega) (by omega)
  have e5 : (Q ^ 4 + Q + 3) * Q = Q ^ 5 + Q ^ 2 + 3 * Q := by ring
  have q6 : 8 * Q ^ 5 ≤ Q ^ 6 := by
    calc 8 * Q ^ 5 ≤ Q * Q ^ 5 := Nat.mul_le_mul_right _ hQ8
      _ = Q ^ 6 := by ring
  have q2 : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have q1 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have q0 : 1 ≤ Q ^ 5 := Nat.one_le_pow _ _ (by omega)
  omega

/-- The tokens of a term are not more than the letters of its word. -/
theorem tokens_length_le {n : ℕ} (t : Term n) : (encTerm_tokens n t).length ≤ (encTerm n t).length := by
  rw [encTerm_length]
  induction encTerm_tokens n t with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- **The constants of a term are bounded by its length.** -/
theorem const_bound {n : ℕ} (t : Term n) {z : ℤ} (h : .inl z ∈ encTerm_tokens n t) :
    z.natAbs ≤ 2 ^ (encTerm n t).length := by
  have hb := (Term.toPolynomial_bounds (Term.const z : Term n)).2
  have e : (Term.const z : Term n).toPolynomial = MvPolynomial.C z := rfl
  rw [e, MvPolynomial.coeffNorm1_C] at hb
  refine hb.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  rw [encTerm_length, encTerm_length]
  have : encTerm_tokens n (Term.const z) = [.inl z] := rfl
  rw [this]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨_, h, rfl⟩)

end Doors.ETR
