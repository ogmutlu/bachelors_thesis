import Doors.Circular.Leg
import Doors.Squared.Conflict

/-!
# Deciding whether two circular doors interfere (thesis, Lemma 3.2)

A circular door is a closed quarter disk. Two quarter disks intersect if and only if

* a leg of one of them meets the other one, or
* the segment between the two hinges lies in both right angles and is not longer than the sum of
  the two radii.

The first condition is decided by `legTest`, and the second one by squaring once. No square roots
remain, so the test uses a fixed number of integer operations, for thresholds at any angle.
-/

namespace Doors

/-- A quarter disk: hinge, and the two legs as vectors. -/
abbrev Quarter := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

/-- The second leg is the first one turned by a right angle, and the legs are not zero. -/
structure Quarter.Valid (q : Quarter) : Prop where
  turn : q.2.2 = (-q.2.1.2, q.2.1.1) ∨ q.2.2 = (q.2.1.2, -q.2.1.1)
  pos : 0 < dot q.2.1 q.2.1

theorem Quarter.Valid.perp {q : Quarter} (h : q.Valid) : dot q.2.1 q.2.2 = 0 := by
  rcases h.turn with e | e <;> rw [e] <;> simp only [dot] <;> ring

theorem Quarter.Valid.length {q : Quarter} (h : q.Valid) :
    dot q.2.2 q.2.2 = dot q.2.1 q.2.1 := by
  rcases h.turn with e | e <;> rw [e] <;> simp only [dot] <;> ring

/-- The scalar product of a real vector and an integer vector. -/
def rdot (x : Plane) (w : ℤ × ℤ) : ℝ := x.1 * w.1 + x.2 * w.2

/-- The points of a quarter disk. -/
def Quarter.Mem (q : Quarter) (x : Plane) : Prop :=
  0 ≤ rdot (x.1 - q.1.1, x.2 - q.1.2) q.2.1 ∧ 0 ≤ rdot (x.1 - q.1.1, x.2 - q.1.2) q.2.2 ∧
    (x.1 - q.1.1) ^ 2 + (x.2 - q.1.2) ^ 2 ≤ (dot q.2.1 q.2.1 : ℤ)

/-- The coefficients for the leg `w` with start `h` and the quarter disk `q`. -/
def legData (x : ((ℤ × ℤ) × (ℤ × ℤ)) × Quarter) : LegData :=
  let d : ℤ × ℤ := (x.1.1.1 - x.2.1.1, x.1.1.2 - x.2.1.2)
  ((dot d x.2.2.1, dot x.1.2 x.2.2.1), (dot d x.2.2.2, dot x.1.2 x.2.2.2),
    dot x.1.2 x.1.2, dot d x.1.2, dot d d - dot x.2.2.1 x.2.2.1)

/-- The segment between the hinges lies in both angles and is short enough. -/
def lensTest (x : Quarter × Quarter) : Bool :=
  let d : ℤ × ℤ := (x.2.1.1 - x.1.1.1, x.2.1.2 - x.1.1.2)
  let r := dot x.1.2.1 x.1.2.1
  let s := dot x.2.2.1 x.2.2.1
  let e := dot d d - r - s
  decide (0 ≤ dot d x.1.2.1) && decide (0 ≤ dot d x.1.2.2) && decide (dot d x.2.2.1 ≤ 0) &&
    decide (dot d x.2.2.2 ≤ 0) && (decide (e ≤ 0) || decide (e * e ≤ 4 * (r * s)))

/-- The test for quarter disks. -/
def quarterTest (x : Quarter × Quarter) : Bool :=
  legTest (legData ((x.1.1, x.1.2.1), x.2)) || legTest (legData ((x.1.1, x.1.2.2), x.2)) ||
    legTest (legData ((x.2.1, x.2.2.1), x.1)) || legTest (legData ((x.2.1, x.2.2.2), x.1)) ||
    lensTest x

/-- The point `h + t * w`. -/
def onLeg (h w : ℤ × ℤ) (t : ℝ) : Plane := (h.1 + t * w.1, h.2 + t * w.2)

theorem legTest_legData {h w : ℤ × ℤ} {q : Quarter} (hw : 0 < dot w w) :
    legTest (legData ((h, w), q)) = true ↔ ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ q.Mem (onLeg h w t) := by
  rw [legTest_iff (by simpa [legData] using hw)]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  simp only [legData, Quarter.Mem, onLeg, rdot, dot]
  push_cast
  refine and_congr (iff_of_eq (congrArg _ (by ring))) (and_congr (iff_of_eq (congrArg _ (by ring))) ?_)
  constructor <;> intro H <;> nlinarith [H]

/-- The ends of a leg belong to the door. -/
theorem Quarter.Valid.mem_onLeg {q : Quarter} (hq : q.Valid) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    q.Mem (onLeg q.1 q.2.1 t) ∧ q.Mem (onLeg q.1 q.2.2 t) := by
  have p : (q.2.1.1 : ℝ) * q.2.2.1 + q.2.1.2 * q.2.2.2 = 0 := by exact_mod_cast hq.perp
  have l : (q.2.2.1 : ℝ) * q.2.2.1 + q.2.2.2 * q.2.2.2 = q.2.1.1 * q.2.1.1 + q.2.1.2 * q.2.1.2 := by
    exact_mod_cast hq.length
  have n : (0 : ℝ) < q.2.1.1 * q.2.1.1 + q.2.1.2 * q.2.1.2 := by exact_mod_cast hq.pos
  have ht : t ^ 2 ≤ 1 := by nlinarith
  simp only [Quarter.Mem, onLeg, rdot, dot]
  push_cast
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have := mul_nonneg h0 n.le; linarith
  · have : t * ((q.2.1.1 : ℝ) * q.2.2.1 + q.2.1.2 * q.2.2.2) = 0 := by rw [p, mul_zero]
    linarith
  · have := mul_le_mul_of_nonneg_right ht n.le; linarith
  · have : t * ((q.2.1.1 : ℝ) * q.2.2.1 + q.2.1.2 * q.2.2.2) = 0 := by rw [p, mul_zero]
    linarith
  · have := mul_nonneg h0 n.le; rw [← l] at this; linarith
  · have := mul_le_mul_of_nonneg_right ht n.le
    have e : t ^ 2 * ((q.2.2.1 : ℝ) * q.2.2.1 + q.2.2.2 * q.2.2.2) =
      t ^ 2 * (q.2.1.1 * q.2.1.1 + q.2.1.2 * q.2.1.2) := by rw [l]
    linarith

/-- A point of the disk that is perpendicular to one leg lies on the other leg. -/
theorem exists_onLeg {h u v : ℤ × ℤ} {x : Plane} (turn : v = (-u.2, u.1) ∨ v = (u.2, -u.1))
    (pos : 0 < dot u u) (hu : rdot (x.1 - h.1, x.2 - h.2) u = 0)
    (hv : 0 ≤ rdot (x.1 - h.1, x.2 - h.2) v)
    (hr : (x.1 - h.1) ^ 2 + (x.2 - h.2) ^ 2 ≤ (dot u u : ℤ)) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ x = onLeg h v t := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨x1, x2⟩ := x
  have n : (0 : ℝ) < u1 * u1 + u2 * u2 := by exact_mod_cast pos
  simp only [rdot, dot] at hu hv hr
  push_cast at hr
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → (v.1 : ℝ) = -ε * u2 → (v.2 : ℝ) = ε * u1 →
      ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ ((x1, x2) : Plane) = onLeg h v t := by
    intro ε hε e1 e2
    rw [e1, e2] at hv
    have a1 : (x1 - h.1) * (u1 * u1 + u2 * u2) =
        ((x1 - h.1) * (-ε * u2) + (x2 - h.2) * (ε * u1)) * (-ε * u2) := by
      linear_combination (u1 : ℝ) * hu - ((x1 - h.1) * u2 ^ 2 - (x2 - h.2) * u1 * u2) * hε
    have a2 : (x2 - h.2) * (u1 * u1 + u2 * u2) =
        ((x1 - h.1) * (-ε * u2) + (x2 - h.2) * (ε * u1)) * (ε * u1) := by
      linear_combination (u2 : ℝ) * hu + ((x1 - h.1) * u1 * u2 - (x2 - h.2) * u1 ^ 2) * hε
    refine ⟨((x1 - h.1) * (-ε * u2) + (x2 - h.2) * (ε * u1)) / (u1 * u1 + u2 * u2),
      ⟨div_nonneg hv n.le, (div_le_one n).2 (abs_le_of_sq_le_sq' ?_ n.le).2⟩, ?_⟩
    · calc _ = ((x1 - h.1) ^ 2 + (x2 - h.2) ^ 2) * (u1 * u1 + u2 * u2) := by
            linear_combination ((x1 - h.1) * -u2 + (x2 - h.2) * u1) ^ 2 * hε -
              ((x1 - h.1) * u1 + (x2 - h.2) * u2) * hu
        _ ≤ _ := by rw [sq (_ + _)]; exact mul_le_mul_of_nonneg_right hr n.le
    · simp only [onLeg, e1, e2]
      refine Prod.ext ?_ ?_
      · rw [div_mul_eq_mul_div, ← a1, mul_div_assoc, div_self n.ne']; simp
      · rw [div_mul_eq_mul_div _ _ (ε * (u1 : ℝ)), ← a2, mul_div_assoc _ _ ((u1 : ℝ) * u1 + u2 * u2),
          div_self n.ne']
        simp
  rcases turn with rfl | rfl
  · exact key 1 (by norm_num) (by push_cast; ring) (by push_cast; ring)
  · exact key (-1) (by norm_num) (by push_cast; ring) (by push_cast; ring)

/-- Walking from a point where all given affine functions are nonnegative to one where some of them
is negative, one of them becomes zero while the others are still nonnegative. -/
theorem exists_crossing {ι : Type*} [Fintype ι] (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hg : ∃ i, g i < 0) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (∀ i, 0 ≤ (1 - t) * f i + t * g i) ∧
      ∃ i, (1 - t) * f i + t * g i = 0 := by
  classical
  obtain ⟨i₀, h₀⟩ := hg
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter (g · < 0)).exists_min_image
    (fun i => f i / (f i - g i)) ⟨i₀, by simpa using h₀⟩
  have hi : g i < 0 := by simpa using hi
  have pos {j} (hj : g j < 0) : 0 < f j - g j := by linarith [hf j]
  refine ⟨f i / (f i - g i), ⟨div_nonneg (hf i) (pos hi).le,
    (div_le_one (pos hi)).2 (by linarith)⟩, fun j => ?_, i, ?_⟩
  · have t0 : 0 ≤ f i / (f i - g i) := div_nonneg (hf i) (pos hi).le
    have t1 : f i / (f i - g i) ≤ 1 := (div_le_one (pos hi)).2 (by linarith)
    rcases lt_or_ge (g j) 0 with hj | hj
    · have := hmin j (by simpa using hj)
      rw [le_div_iff₀ (pos hj)] at this
      linarith
    · have := mul_nonneg (sub_nonneg.2 t1) (hf j)
      have := mul_nonneg t0 hj
      linarith
  · have := (pos hi).ne'
    field_simp
    ring

/-- The segment between two points of a disk stays in the disk. -/
theorem disk_convex {a b c d r t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : a ^ 2 + b ^ 2 ≤ r)
    (h' : c ^ 2 + d ^ 2 ≤ r) : ((1 - t) * a + t * c) ^ 2 + ((1 - t) * b + t * d) ^ 2 ≤ r := by
  have e1 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 h1)
  have e2 := mul_le_mul_of_nonneg_left h' h0
  have e3 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (add_nonneg (sq_nonneg (a - c))
    (sq_nonneg (b - d)))
  nlinarith

/-- Comparing a squared length with the square of a sum of two square roots. -/
theorem length_test (D R S : ℤ) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    (D - R - S ≤ 0 ∨ (D - R - S) * (D - R - S) ≤ 4 * (R * S)) ↔ (D : ℝ) ≤ (√R + √S) ^ 2 := by
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hS' : (0 : ℝ) ≤ S := by exact_mod_cast hS
  have e : (√R + √S) ^ 2 = R + S + 2 * (√R * √S) := by
    rw [add_sq, Real.sq_sqrt hR', Real.sq_sqrt hS']; ring
  have e' : (2 * (√R * √S)) ^ 2 = 4 * (R * S) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hR', Real.sq_sqrt hS']; ring
  have n : 0 ≤ 2 * (√R * √S) := by positivity
  rw [e]
  constructor
  · rintro (h | h)
    · have : (D : ℝ) - R - S ≤ 0 := by exact_mod_cast h
      linarith
    · have h : ((D : ℝ) - R - S) * (D - R - S) ≤ 4 * (R * S) := by exact_mod_cast h
      have : (D : ℝ) - R - S ≤ 2 * (√R * √S) :=
        (abs_le_of_sq_le_sq' (by rw [e', sq]; exact h) n).2
      linarith
  · intro h
    refine or_iff_not_imp_left.2 fun h0 => ?_
    have h0 : (0 : ℝ) < D - R - S := by exact_mod_cast not_le.1 h0
    have := pow_le_pow_left₀ h0.le (show (D : ℝ) - R - S ≤ 2 * (√R * √S) by linarith) 2
    rw [e', sq] at this
    exact_mod_cast this

/-- The four functions that describe the two right angles. -/
def angles (x : Quarter × Quarter) (v : Plane) : Fin 4 → ℝ :=
  ![rdot (v.1 - x.1.1.1, v.2 - x.1.1.2) x.1.2.1, rdot (v.1 - x.1.1.1, v.2 - x.1.1.2) x.1.2.2,
    rdot (v.1 - x.2.1.1, v.2 - x.2.1.2) x.2.2.1, rdot (v.1 - x.2.1.1, v.2 - x.2.1.2) x.2.2.2]

/-- **Correctness of the test**: it decides whether two quarter disks have a common point. -/
theorem quarterTest_iff {p q : Quarter} (hp : p.Valid) (hq : q.Valid) :
    quarterTest (p, q) = true ↔ ∃ x, p.Mem x ∧ q.Mem x := by
  have hp2 : 0 < dot p.2.2 p.2.2 := hp.length ▸ hp.pos
  have hq2 : 0 < dot q.2.2 q.2.2 := hq.length ▸ hq.pos
  simp only [quarterTest, Bool.or_eq_true, legTest_legData hp.pos, legTest_legData hq.pos,
    legTest_legData hp2, legTest_legData hq2]
  have hR : (0 : ℝ) < dot p.2.1 p.2.1 := by exact_mod_cast hp.pos
  have hS : (0 : ℝ) < dot q.2.1 q.2.1 := by exact_mod_cast hq.pos
  have r1 := Real.sqrt_pos.2 hR
  have r2 := Real.sqrt_pos.2 hS
  -- the point that divides the segment between the hinges in the ratio of the radii
  obtain ⟨l, l0, l1, el, el'⟩ : ∃ l : ℝ, 0 < l ∧ 0 < 1 - l ∧
      l * (√(dot p.2.1 p.2.1) + √(dot q.2.1 q.2.1)) = √(dot p.2.1 p.2.1) ∧
      (1 - l) * (√(dot p.2.1 p.2.1) + √(dot q.2.1 q.2.1)) = √(dot q.2.1 q.2.1) := by
    refine ⟨√(dot p.2.1 p.2.1) / (√(dot p.2.1 p.2.1) + √(dot q.2.1 q.2.1)), by positivity, ?_, ?_, ?_⟩
    · rw [sub_pos, div_lt_one (by positivity)]; linarith
    · field_simp
    · field_simp; ring
  let d : ℤ × ℤ := (q.1.1 - p.1.1, q.1.2 - p.1.2)
  let m : Plane := (p.1.1 + l * d.1, p.1.2 + l * d.2)
  have disks (h : (dot d d : ℝ) ≤ (√(dot p.2.1 p.2.1) + √(dot q.2.1 q.2.1)) ^ 2) :
      (m.1 - p.1.1) ^ 2 + (m.2 - p.1.2) ^ 2 ≤ (dot p.2.1 p.2.1 : ℤ) ∧
      (m.1 - q.1.1) ^ 2 + (m.2 - q.1.2) ^ 2 ≤ (dot q.2.1 q.2.1 : ℤ) := by
    constructor
    · calc _ = l ^ 2 * (dot d d : ℝ) := by simp only [m, dot]; push_cast; ring
        _ ≤ l ^ 2 * (√(dot p.2.1 p.2.1) + √(dot q.2.1 q.2.1)) ^ 2 := by gcongr
        _ = _ := by rw [← mul_pow, el, Real.sq_sqrt hR.le]
    · calc _ = (1 - l) ^ 2 * (dot d d : ℝ) := by simp only [m, d, dot]; push_cast; ring
        _ ≤ (1 - l) ^ 2 * (√(dot p.2.1 p.2.1) + √(dot q.2.1 q.2.1)) ^ 2 := by gcongr
        _ = _ := by rw [← mul_pow, el', Real.sq_sqrt hS.le]
  have hm : angles (p, q) m = ![l * dot d p.2.1, l * dot d p.2.2, -((1 - l) * dot d q.2.1),
      -((1 - l) * dot d q.2.2)] := by
    funext i
    fin_cases i <;> simp [angles, m, d, rdot, dot] <;> ring
  have lens : lensTest (p, q) = true ↔ (∀ i, 0 ≤ angles (p, q) m i) ∧
      (dot d d : ℝ) ≤ (√(dot p.2.1 p.2.1) + √(dot q.2.1 q.2.1)) ^ 2 := by
    rw [← length_test _ _ _ hp.pos.le hq.pos.le, hm]
    simp only [lensTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.forall_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true, and_assoc,
      mul_nonneg_iff_of_pos_left l0, neg_nonneg, d]
    have np (z : ℤ) : (1 - l) * (z : ℝ) ≤ 0 ↔ z ≤ 0 := by
      rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left l1]; norm_cast
    simp only [np, Int.cast_nonneg_iff]
  constructor
  · rintro ((((⟨t, ht, h⟩ | ⟨t, ht, h⟩) | ⟨t, ht, h⟩) | ⟨t, ht, h⟩) | h)
    · exact ⟨_, (hp.mem_onLeg ht.1 ht.2).1, h⟩
    · exact ⟨_, (hp.mem_onLeg ht.1 ht.2).2, h⟩
    · exact ⟨_, h, (hq.mem_onLeg ht.1 ht.2).1⟩
    · exact ⟨_, h, (hq.mem_onLeg ht.1 ht.2).2⟩
    · obtain ⟨h1, h2⟩ := lens.1 h
      exact ⟨m, ⟨h1 0, h1 1, (disks h2).1⟩, h1 2, h1 3, (disks h2).2⟩
  · rintro ⟨x, ⟨a1, a2, a3⟩, b1, b2, b3⟩
    have short : (dot d d : ℝ) ≤ (√(dot p.2.1 p.2.1) + √(dot q.2.1 q.2.1)) ^ 2 := by
      have cs : ((x.1 - p.1.1) * (x.1 - q.1.1) + (x.2 - p.1.2) * (x.2 - q.1.2)) ^ 2 ≤
          (√(dot p.2.1 p.2.1) * √(dot q.2.1 q.2.1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hS.le]
        refine le_trans ?_ (mul_le_mul a3 b3 (by positivity) hR.le)
        nlinarith [sq_nonneg ((x.1 - p.1.1) * (x.2 - q.1.2) - (x.2 - p.1.2) * (x.1 - q.1.1))]
      have := (abs_le_of_sq_le_sq' cs (by positivity)).1
      rw [add_sq, Real.sq_sqrt hR.le, Real.sq_sqrt hS.le]
      calc (dot d d : ℝ) = ((x.1 - p.1.1) ^ 2 + (x.2 - p.1.2) ^ 2) +
            ((x.1 - q.1.1) ^ 2 + (x.2 - q.1.2) ^ 2) -
            2 * ((x.1 - p.1.1) * (x.1 - q.1.1) + (x.2 - p.1.2) * (x.2 - q.1.2)) := by
              simp only [d, dot]; push_cast; ring
        _ ≤ _ := by linarith
    by_cases hall : ∀ i, 0 ≤ angles (p, q) m i
    · exact .inr (lens.2 ⟨hall, short⟩)
    push Not at hall
    obtain ⟨t, ⟨t0, t1⟩, hn, i, hi⟩ := exists_crossing (angles (p, q) x) (angles (p, q) m)
      (by simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]; exact ⟨a1, a2, b1, b2⟩) hall
    let y : Plane := ((1 - t) * x.1 + t * m.1, (1 - t) * x.2 + t * m.2)
    have hy : ∀ i, (1 - t) * angles (p, q) x i + t * angles (p, q) m i = angles (p, q) y i := by
      intro i
      fin_cases i <;> simp [angles, y, rdot] <;> ring
    simp only [hy] at hn hi
    have d1 : (y.1 - p.1.1) ^ 2 + (y.2 - p.1.2) ^ 2 ≤ (dot p.2.1 p.2.1 : ℤ) := by
      refine le_trans (le_of_eq ?_) (disk_convex t0 t1 a3 (disks short).1)
      simp only [y]; ring
    have d2 : (y.1 - q.1.1) ^ 2 + (y.2 - q.1.2) ^ 2 ≤ (dot q.2.1 q.2.1 : ℤ) := by
      refine le_trans (le_of_eq ?_) (disk_convex t0 t1 b3 (disks short).2)
      simp only [y]; ring
    have turn' {u v : ℤ × ℤ} (h : v = (-u.2, u.1) ∨ v = (u.2, -u.1)) :
        u = (-v.2, v.1) ∨ u = (v.2, -v.1) := by
      rcases h with rfl | rfl
      · right; simp
      · left; simp
    have my1 : p.Mem y := ⟨hn 0, hn 1, d1⟩
    have my2 : q.Mem y := ⟨hn 2, hn 3, d2⟩
    fin_cases i
    · obtain ⟨s, hs, e⟩ := exists_onLeg hp.turn hp.pos hi (hn 1) d1
      exact .inl (.inl (.inl (.inr ⟨s, hs, e ▸ my2⟩)))
    · obtain ⟨s, hs, e⟩ := exists_onLeg (turn' hp.turn) hp2 hi (hn 0) (hp.length ▸ d1)
      exact .inl (.inl (.inl (.inl ⟨s, hs, e ▸ my2⟩)))
    · obtain ⟨s, hs, e⟩ := exists_onLeg hq.turn hq.pos hi (hn 3) d2
      exact .inl (.inr ⟨s, hs, e ▸ my1⟩)
    · obtain ⟨s, hs, e⟩ := exists_onLeg (turn' hq.turn) hq2 hi (hn 2) (hq.length ▸ d2)
      exact .inl (.inl (.inr ⟨s, hs, e ▸ my1⟩))

/-! ### Doors as quarter disks -/

/-- The quarter disk of a circular door. -/
def toQuarter (x : Threshold × Orientation) : Quarter :=
  if x.2.hinge then
    (((x.1.b.1 : ℤ), (x.1.b.2 : ℤ)), (-(vecAlong x.1).1, -(vecAlong x.1).2), vecAcross x.1 x.2.side)
  else (((x.1.a.1 : ℤ), (x.1.a.2 : ℤ)), vecAlong x.1, vecAcross x.1 x.2.side)

/-- Two circular doors interfere. -/
def circleConflict (x : (Threshold × Orientation) × (Threshold × Orientation)) : Bool :=
  quarterTest (toQuarter x.1, toQuarter x.2)

theorem toQuarter_valid {d : Threshold} (hd : d.a ≠ d.b) (o : Orientation) :
    (toQuarter (d, o)).Valid := by
  have pos : 0 < dot (vecAlong d) (vecAlong d) := by
    have : (vecAlong d).1 ≠ 0 ∨ (vecAlong d).2 ≠ 0 := by
      by_contra h
      push Not at h
      simp only [vecAlong] at h
      exact hd (Prod.ext (by omega) (by omega))
    simp only [dot]
    rcases this with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (vecAlong d).2]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (vecAlong d).1]
  obtain ⟨s, h⟩ := o
  constructor
  · cases s <;> cases h <;> simp [toQuarter, vecAcross]
  · cases h
    · simpa [toQuarter] using pos
    · simpa [toQuarter, dot] using pos

/-- The points of a quarter disk in the coordinates given by its legs. -/
theorem Quarter.Valid.mem_iff {q : Quarter} (hq : q.Valid) {x : Plane} :
    q.Mem x ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 ≤ 1 ∧
      x = (q.1.1 + s * q.2.1.1 + t * q.2.2.1, q.1.2 + s * q.2.1.2 + t * q.2.2.2) := by
  obtain ⟨h, ⟨u1, u2⟩, v⟩ := q
  obtain ⟨x1, x2⟩ := x
  have n : (0 : ℝ) < u1 * u1 + u2 * u2 := by exact_mod_cast hq.pos
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → (v.1 : ℝ) = -ε * u2 → (v.2 : ℝ) = ε * u1 →
      (Quarter.Mem (h, (u1, u2), v) (x1, x2) ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 ≤ 1 ∧
        ((x1, x2) : Plane) = (h.1 + s * u1 + t * v.1, h.2 + s * u2 + t * v.2)) := by
    intro ε hε e1 e2
    simp only [Quarter.Mem, rdot, dot, e1, e2, Prod.mk.injEq]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3⟩
      have n' : (u1 : ℝ) ^ 2 + u2 ^ 2 ≠ 0 := by rw [sq, sq]; exact n.ne'
      refine ⟨((x1 - h.1) * u1 + (x2 - h.2) * u2) / (u1 * u1 + u2 * u2),
        ((x1 - h.1) * (-ε * u2) + (x2 - h.2) * (ε * u1)) / (u1 * u1 + u2 * u2),
        div_nonneg h1 n.le, div_nonneg h2 n.le, ?_, ?_, ?_⟩
      · rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
        calc _ = ((x1 - h.1) ^ 2 + (x2 - h.2) ^ 2) * (u1 * u1 + u2 * u2) := by
              linear_combination ((x1 - h.1) * -u2 + (x2 - h.2) * u1) ^ 2 * hε
          _ ≤ (u1 * u1 + u2 * u2) * (u1 * u1 + u2 * u2) := mul_le_mul_of_nonneg_right h3 n.le
          _ = _ := (sq _).symm
      · field_simp
        linear_combination (-(x1 - h.1) * u2 ^ 2 + (x2 - h.2) * u1 * u2) * hε
      · field_simp
        linear_combination ((x1 - h.1) * u1 * u2 - (x2 - h.2) * u1 ^ 2) * hε
    · rintro ⟨s, t, h1, h2, h3, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · refine (mul_nonneg h1 n.le).trans_eq ?_; ring
      · refine (mul_nonneg h2 n.le).trans_eq ?_
        linear_combination (-t * (u1 ^ 2 + u2 ^ 2)) * hε
      · refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left n.le h3)
        linear_combination (t ^ 2 * (u1 ^ 2 + u2 ^ 2)) * hε
  rcases hq.turn with e | e <;> simp only at e <;> subst e
  · exact key 1 (by norm_num) (by push_cast; ring) (by push_cast; ring)
  · exact key (-1) (by norm_num) (by push_cast; ring) (by push_cast; ring)

theorem mem_doorRegion_iff {d : Threshold} (hd : d.a ≠ d.b) (o : Orientation) (x : Plane) :
    x ∈ doorRegion .circular d o ↔ (toQuarter (d, o)).Mem x := by
  rw [(toQuarter_valid hd o).mem_iff]
  constructor
  · rintro ⟨⟨s, t⟩, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨s, t, h1, h2, h3, ?_⟩
    obtain ⟨σ, h⟩ := o
    cases σ <;> cases h <;> simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane,
      toQuarter, vecAlong, vecAcross]
  · rintro ⟨s, t, h1, h2, h3, rfl⟩
    refine ⟨(s, t), ⟨h1, h2, h3⟩, ?_⟩
    obtain ⟨σ, h⟩ := o
    cases σ <;> cases h <;> simp [Threshold.hingePoint, Threshold.along, Threshold.across, toPlane,
      toQuarter, vecAlong, vecAcross]

/-- The test is correct for proper thresholds. -/
theorem circleConflict_iff {d e : Threshold} (hd : d.a ≠ d.b) (he : e.a ≠ e.b)
    (o o' : Orientation) :
    circleConflict ((d, o), (e, o')) = true ↔ Interferes .circular d o e o' := by
  rw [circleConflict, quarterTest_iff (toQuarter_valid hd o) (toQuarter_valid he o')]
  simp only [← mem_doorRegion_iff hd, ← mem_doorRegion_iff he]
  rfl

end Doors
