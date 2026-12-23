import Doors.ETR.Atoms
import CslibFrontier.Foundations.Analysis.MvPolynomial.CoordinateCriticalLimit
import CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.CoordinateCharacteristicPolynomial
import CslibFrontier.Logics.RealArithmetic.ModularEvaluation
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# A bound on some zero of a term

If an integer term has a real zero, then it has one whose coordinates are at most `2 ^ ballExp L` in absolute
value, where `L` is the length of the term's word. This is the quantitative fact behind [AAM18, Corollary 9]; here
it comes from the library's critical-point grid (`exists_mem_coordinateRootGrid_of_isClopen`) and Cauchy's bound.
-/

namespace Doors.ETR

open Cslib.Logic.RealArithmetic MvPolynomial.CriticalSystem

/-- The exponent of the ball. -/
def ballExp (L : ℕ) : ℕ := parametricCoordinateCoeffNormExponent L (2 * L + 1) (2 * L) + 1

/-- Cauchy's bound for integer polynomials. -/
theorem abs_root_le {Q : Polynomial ℤ} (hQ : Q ≠ 0) {r : ℝ} (h : (Q.map (Int.castRingHom ℝ)).IsRoot r) :
    |r| ≤ Q.coeffNorm1 + 1 := by
  have hQ' : Q.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℝ))).2 hQ
  have h1 := Polynomial.IsRoot.norm_lt_cauchyBound hQ' h
  have hlead : (1 : NNReal) ≤ ‖(Q.map (Int.castRingHom ℝ)).leadingCoeff‖₊ := by
    rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _), ← NNReal.coe_le_coe]
    simp only [eq_intCast, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.2 hQ)
  have hsup : (Finset.range (Q.map (Int.castRingHom ℝ)).natDegree).sup
      (fun i => ‖(Q.map (Int.castRingHom ℝ)).coeff i‖₊) ≤ (Q.coeffNorm1 : NNReal) := by
    refine Finset.sup_le fun i _ => ?_
    rw [Polynomial.coeff_map, ← NNReal.coe_le_coe]
    simp only [eq_intCast, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_natCast]
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Polynomial.natAbs_coeff_le_coeffNorm1 Q i
  have h2 : Polynomial.cauchyBound (Q.map (Int.castRingHom ℝ)) ≤ (Q.coeffNorm1 : NNReal) + 1 := by
    rw [Polynomial.cauchyBound]
    gcongr
    exact (div_le_self (by positivity) hlead).trans hsup
  have h3 : (‖r‖₊ : ℝ) < (Q.coeffNorm1 : ℝ) + 1 := by
    have := lt_of_lt_of_le h1 h2
    exact_mod_cast this
  simp only [coe_nnNorm, Real.norm_eq_abs] at h3
  exact h3.le

/-- **The ball theorem** for terms whose word has length `L`. -/
theorem exists_zero_le {L : ℕ} (t : Term L) (hlen : (encTerm L t).length = L) (h : ∃ x, t.eval x = 0) :
    ∃ x, t.eval x = 0 ∧ ∀ i, |x i| ≤ 2 ^ ballExp L := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx, fun i => i.elim0⟩
  obtain ⟨x0, hx0⟩ := h
  have hb := Term.toPolynomial_bounds t
  rw [hlen] at hb
  set F := t.toPolynomial ^ 2 with hFdef
  have hell : 1 ≤ 2 * L + 1 := by omega
  have hell2 : 2 ≤ 2 * L + 1 := by omega
  have he : Even (2 * L + 1 + 1) := ⟨L + 1, by ring⟩
  have hF : F.totalDegree ≤ 2 * L + 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by have := hb.1; omega)
  have hnorm : F.coeffNorm1 ≤ 2 ^ (2 * L) := by
    refine (MvPolynomial.coeffNorm1_pow_le _ _).trans ?_
    rw [show 2 * L = L * 2 by ring, pow_mul]
    exact Nat.pow_le_pow_left hb.2 2
  have ev : ∀ x : Fin L → ℝ, MvPolynomial.eval x (F.map (Int.castRingHom ℝ)) = (t.eval x) ^ 2 := by
    intro x
    rw [MvPolynomial.eval_map, hFdef, MvPolynomial.eval₂_pow, Term.eval_toPolynomial]
  have hFn : ∀ x, 0 ≤ MvPolynomial.eval x (F.map (Int.castRingHom ℝ)) := fun x => by rw [ev]; positivity
  obtain ⟨z, -, hz⟩ := exists_mem_coordinateRootGrid_of_isClopen hell he F hF hFn Set.univ isClopen_univ
    ⟨⟨x0, by rw [ev, hx0]; ring⟩, trivial⟩
  refine ⟨z.val, ?_, fun i => ?_⟩
  · have := z.2
    rw [ev] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · have hr := (mem_coordinateRootGrid.1 hz) i
    have hQ := leadingCoeff_swap_parametricCoordinatePolynomial_ne_zero hell F hF i
    have hbd := (leadingCoeff_swap_parametricCoordinatePolynomial_bounds hell2 F hF hnorm i).2
    have := abs_root_le hQ hr
    calc |z.val i| ≤ _ + 1 := this
      _ ≤ (2 : ℝ) ^ parametricCoordinateCoeffNormExponent L (2 * L + 1) (2 * L) + 1 := by
          gcongr; exact_mod_cast hbd
      _ ≤ 2 ^ ballExp L := by
          rw [ballExp, pow_succ]
          have := one_le_pow₀ (M₀ := ℝ) (n := parametricCoordinateCoeffNormExponent L (2 * L + 1) (2 * L))
            (by norm_num : (1 : ℝ) ≤ 2)
          linarith

end Doors.ETR
