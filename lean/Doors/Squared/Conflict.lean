import Doors.Problems
import Doors.Squared.Elimination

/-!
# Deciding whether two squared doors interfere

A point of the first square has the form `a + s * u + t * w` with `s, t ∈ [0, 1]`, where `u` is the
vector along the threshold and `w` is perpendicular to it. The point lies in the second square
if its products with the two edge vectors of that square are in the right range. This gives eight
linear inequalities in `s` and `t` with integer coefficients.
-/

namespace Doors

open Cslib.Complexity Turing.MultiTapeTM

/-- The vector along a threshold. -/
def vecAlong (d : Threshold) : ℤ × ℤ := ((d.b.1 : ℤ) - d.a.1, (d.b.2 : ℤ) - d.a.2)

/-- The vector across a threshold, to the given side. -/
def vecAcross (d : Threshold) (s : Bool) : ℤ × ℤ :=
  if s then (-(vecAlong d).2, (vecAlong d).1) else ((vecAlong d).2, -(vecAlong d).1)

/-- The scalar product. -/
def dot (v w : ℤ × ℤ) : ℤ := v.1 * w.1 + v.2 * w.2

/-- The vector from the start of the second threshold to the start of the first one. -/
def offset (d e : Threshold) : ℤ × ℤ := ((d.a.1 : ℤ) - e.a.1, (d.a.2 : ℤ) - e.a.2)

/-- The two inequalities `0 ≤ s * p + t * q + r ≤ n`. -/
def between (p q r n : ℤ) : List Ineq := [(p, q, r), (-p, -q, n - r)]

/-- The inequalities for a common point of two squared doors. -/
def squareSystem (x : (Threshold × Bool) × (Threshold × Bool)) : List Ineq :=
  between 1 0 0 1 ++ (between 0 1 0 1 ++
    (between (dot (vecAlong x.1.1) (vecAlong x.2.1)) (dot (vecAcross x.1.1 x.1.2) (vecAlong x.2.1))
      (dot (offset x.1.1 x.2.1) (vecAlong x.2.1)) (dot (vecAlong x.2.1) (vecAlong x.2.1)) ++
    between (dot (vecAlong x.1.1) (vecAcross x.2.1 x.2.2))
      (dot (vecAcross x.1.1 x.1.2) (vecAcross x.2.1 x.2.2))
      (dot (offset x.1.1 x.2.1) (vecAcross x.2.1 x.2.2)) (dot (vecAlong x.2.1) (vecAlong x.2.1))))

/-- Two squared doors interfere. -/
def squareConflict (x : (Threshold × Bool) × (Threshold × Bool)) : Bool := feasible (squareSystem x)

theorem between_holds {p q r n : ℤ} {s t : ℝ} :
    (∀ c ∈ between p q r n, c.Holds s t) ↔
      0 ≤ p * s + q * t + r ∧ (p * s + q * t + r : ℝ) ≤ n := by
  simp only [between, Ineq.Holds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Int.cast_neg, Int.cast_sub]
  exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- Membership in a squared door, in the coordinates of the door. -/
theorem mem_squared {d : Threshold} {σ : Bool} {v : Plane} :
    v ∈ doorRegion .squared d ⟨σ, false⟩ ↔ ∃ s t : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ t ∧ t ≤ 1) ∧
      v.1 = d.a.1 + s * (vecAlong d).1 + t * (vecAcross d σ).1 ∧
      v.2 = d.a.2 + s * (vecAlong d).2 + t * (vecAcross d σ).2 := by
  constructor
  · rintro ⟨⟨s, t⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨s, t, ⟨h1, h2⟩, ⟨h3, h4⟩, ?_, ?_⟩ <;> cases σ <;>
      simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane, vecAlong, vecAcross]
  · rintro ⟨s, t, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    refine ⟨(s, t), ⟨h1, h2, h3, h4⟩, ?_⟩
    ext <;> [rw [h5]; rw [h6]] <;> cases σ <;>
      simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane, vecAlong, vecAcross]

/-- Membership in a squared door by scalar products. -/
theorem mem_squared_iff_dot {d : Threshold} (hd : d.a ≠ d.b) {σ : Bool} {v : Plane} :
    let u := vecAlong d
    let w := vecAcross d σ
    let n : ℝ := (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2
    v ∈ doorRegion .squared d ⟨σ, false⟩ ↔
      (0 ≤ (v.1 - d.a.1) * u.1 + (v.2 - d.a.2) * u.2 ∧
        (v.1 - d.a.1) * u.1 + (v.2 - d.a.2) * u.2 ≤ n) ∧
      (0 ≤ (v.1 - d.a.1) * w.1 + (v.2 - d.a.2) * w.2 ∧
        (v.1 - d.a.1) * w.1 + (v.2 - d.a.2) * w.2 ≤ n) := by
  intro u w n
  have hn : 0 < n := by
    have : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra h
      push Not at h
      simp only [u, vecAlong] at h
      exact hd (Prod.ext (by omega) (by omega))
    rcases this with h | h
    · have : (0 : ℝ) < (u.1 : ℝ) ^ 2 := by positivity
      simp only [n]; positivity
    · have : (0 : ℝ) < (u.2 : ℝ) ^ 2 := by positivity
      simp only [n]; positivity
  have hw : (w.1 : ℝ) = (if σ then -1 else 1) * u.2 ∧ (w.2 : ℝ) = (if σ then 1 else -1) * u.1 := by
    cases σ <;> simp [w, u, vecAcross]
  have hσ : ((if σ then -1 else 1 : ℝ)) ^ 2 = 1 ∧ (if σ then 1 else -1 : ℝ) = -(if σ then -1 else 1) := by
    cases σ <;> simp
  rw [mem_squared]
  obtain ⟨hw1, hw2⟩ := hw
  rw [hσ.2] at hw2
  change (∃ s t : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ t ∧ t ≤ 1) ∧ v.1 = d.a.1 + s * u.1 + t * w.1 ∧
    v.2 = d.a.2 + s * u.2 + t * w.2) ↔ _
  rw [hw1, hw2]
  generalize (if σ then -1 else 1 : ℝ) = ε at hσ
  have hε := hσ.1
  constructor
  · rintro ⟨s, t, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    have e1 : (v.1 - d.a.1) * u.1 + (v.2 - d.a.2) * u.2 = s * n := by rw [h5, h6]; simp only [n]; ring
    have e2 : (v.1 - d.a.1) * (ε * u.2) + (v.2 - d.a.2) * (-ε * u.1) = t * n := by
      rw [h5, h6]; simp only [n]; linear_combination (t * (u.1 ^ 2 + u.2 ^ 2) : ℝ) * hε
    rw [e1, e2]
    refine ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨((v.1 - d.a.1) * u.1 + (v.2 - d.a.2) * u.2) / n,
      ((v.1 - d.a.1) * (ε * u.2) + (v.2 - d.a.2) * (-ε * u.1)) / n,
      ⟨by positivity, (div_le_one hn).2 h2⟩, ⟨by positivity, (div_le_one hn).2 h4⟩, ?_, ?_⟩
    · field_simp
      simp only [n]
      linear_combination (-(v.1 - d.a.1) * u.2 ^ 2 + (v.2 - d.a.2) * u.1 * u.2 : ℝ) * hε
    · field_simp
      simp only [n]
      linear_combination ((v.1 - d.a.1) * u.1 * u.2 - (v.2 - d.a.2) * u.1 ^ 2 : ℝ) * hε

/-- The test is correct for proper thresholds. -/
theorem squareConflict_iff {d e : Threshold} (he : e.a ≠ e.b) (σ τ : Bool) :
    squareConflict ((d, σ), (e, τ)) = true ↔ Interferes .squared d ⟨σ, false⟩ e ⟨τ, false⟩ := by
  rw [squareConflict, feasible_iff]
  simp only [squareSystem, List.mem_append, or_imp, forall_and, between_holds]
  constructor
  · rintro ⟨s, t, h1, h2, h3, h4⟩
    refine ⟨((d.a.1 : ℝ) + s * (vecAlong d).1 + t * (vecAcross d σ).1,
      (d.a.2 : ℝ) + s * (vecAlong d).2 + t * (vecAcross d σ).2), mem_squared.2 ⟨s, t, ?_, ?_, rfl, rfl⟩,
      (mem_squared_iff_dot he).2 ⟨?_, ?_⟩⟩
    · simpa using h1
    · simpa using h2
    · simp only [dot, offset] at h3; push_cast at h3
      constructor <;> [refine h3.1.trans_eq ?_; refine Eq.trans_le ?_ (h3.2.trans_eq ?_)] <;> ring
    · simp only [dot, offset] at h4; push_cast at h4
      constructor <;> [refine h4.1.trans_eq ?_; refine Eq.trans_le ?_ (h4.2.trans_eq ?_)] <;> ring
  · rintro ⟨v, hv, hv'⟩
    obtain ⟨s, t, h1, h2, h5, h6⟩ := mem_squared.1 hv
    obtain ⟨h3, h4⟩ := (mem_squared_iff_dot he).1 hv'
    rw [h5, h6] at h3 h4
    refine ⟨s, t, by simpa using h1, by simpa using h2, ?_, ?_⟩
    · simp only [dot, offset]; push_cast
      constructor <;> [refine h3.1.trans_eq ?_; refine Eq.trans_le ?_ (h3.2.trans_eq ?_)] <;> ring
    · simp only [dot, offset]; push_cast
      constructor <;> [refine h4.1.trans_eq ?_; refine Eq.trans_le ?_ (h4.2.trans_eq ?_)] <;> ring

end Doors
