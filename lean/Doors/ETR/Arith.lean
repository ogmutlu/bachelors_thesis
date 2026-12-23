import Doors.ETR.Atoms

/-!
# Arithmetic with inversions and additions [AAM18]

All gadgets use the constants of `constAtoms` and write their helper variables to `h, h + 1, …`. Every
gadget comes with a soundness lemma, which holds for all real values, and a completeness lemma, which gives
helper values in `[1/2, 2]`.

* `sq x r h`: `r = x²`, for `x ∈ [7/8, 9/8]`, via `1/(x - 1/4) - 1/(x + 3/4) = 1/(x² + x/2 - 3/16)`.
* `mul x y z h`: `z = x y`, for `x, y ∈ [7/8, 9/8]`, via `((x + y)/2)² = (x² + y²)/4 + x y/2`.
* `smul a b c h`: small values: `a = x + 7/8`, `b = y + 7/8`, `c = x y + 7/8`, for `x, y ∈ [-1/8, 1/8]`.
* `sadd a b c h`: `c = x + y + 7/8`.
* `copy a b h`: `b = a`, by two inversions.
-/

namespace Doors.ETR

/-- Values in `[1/2, 2]`. -/
def InRange (y : ℝ) : Prop := 1 / 2 ≤ y ∧ y ≤ 2

theorem getD_append_left' {l l' : List ℝ} {j : ℕ} (h : j < l.length) : (l ++ l').getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' (l l' : List ℝ) (j : ℕ) : (l ++ l').getD (l.length + j) 0 = l'.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem inv_diff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a - b = 1) : (1 / b - 1 / a) * (a * b) = 1 := by
  rw [sub_mul, show 1 / b * (a * b) = a by field_simp, show 1 / a * (a * b) = b by field_simp]
  exact h

/-! ### Squares -/

/-- `r = x²` with helpers `h, …, h + 10`. -/
def sq (x r h : ℕ) : List Atom :=
  eqAdd x 3 h ++ inv (h + 1) h ++ eqAdd (h + 2) 0 h ++ inv (h + 3) (h + 2) ++ eqAdd (h + 4) (h + 1) (h + 3) ++
    inv (h + 4) (h + 5) ++ eqAdd x 5 (h + 6) ++ eqAdd (h + 7) 3 (h + 6) ++ eqAdd (h + 8) (h + 8) (h + 7) ++
    eqAdd (h + 9) (h + 8) (h + 5) ++ eqAdd (h + 9) 3 (h + 10) ++ eqAdd r 1 (h + 10)

theorem sq_sound {v : ℕ → ℝ} {x r h : ℕ} (hc : Consts v) (H : AllHold v (sq x r h)) : v r = v x ^ 2 := by
  obtain ⟨h0, h1, -, h3, -, h5, -⟩ := hc
  simp only [sq, allHold_append, allHold_eqAdd, allHold_inv, and_assoc, h0, h1, h3, h5] at H
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12⟩ := H
  have k1 : v (h + 4) * (v h * v (h + 2)) = 1 := by
    linear_combination (v h * v (h + 2)) * E5 - v (h + 2) * E2 + v h * E4 - E3
  have k2 : v (h + 5) = v h * v (h + 2) := by
    linear_combination (-v (h + 5)) * k1 + (v h * v (h + 2)) * E6
  have ha : v h = v x + 3 / 4 := by linarith
  have hb : v (h + 2) = v x - 1 / 4 := by linarith
  rw [ha, hb] at k2
  have : v (h + 5) = v x ^ 2 + v x / 2 - 3 / 16 := by rw [k2]; ring
  linarith

/-- The helper values of `sq`. -/
noncomputable def sqVals (x : ℝ) : List ℝ :=
  [x + 3 / 4, 1 / (x + 3 / 4), x - 1 / 4, 1 / (x - 1 / 4), 1 / (x - 1 / 4) - 1 / (x + 3 / 4),
    (x + 3 / 4) * (x - 1 / 4), x + 7 / 8, x + 1 / 8, (x + 1 / 8) / 2,
    (x + 3 / 4) * (x - 1 / 4) - (x + 1 / 8) / 2, (x + 3 / 4) * (x - 1 / 4) - (x + 1 / 8) / 2 + 3 / 4]

@[simp] theorem sqVals_length (x : ℝ) : (sqVals x).length = 11 := rfl

theorem sq_complete {v : ℕ → ℝ} {x r h : ℕ} (hc : Consts v) (hx : 7 / 8 ≤ v x ∧ v x ≤ 9 / 8)
    (hr : v r = v x ^ 2) (hh : ∀ j < 11, v (h + j) = (sqVals (v x)).getD j 0) : AllHold v (sq x r h) := by
  obtain ⟨h0, h1, -, h3, -, h5, -⟩ := hc
  have g := fun j (hj : j < 11) => hh j hj
  simp only [sqVals] at g
  have g0 := g 0 (by norm_num); have g1 := g 1 (by norm_num); have g2 := g 2 (by norm_num)
  have g3 := g 3 (by norm_num); have g4 := g 4 (by norm_num); have g5 := g 5 (by norm_num)
  have g6 := g 6 (by norm_num); have g7 := g 7 (by norm_num); have g8 := g 8 (by norm_num)
  have g9 := g 9 (by norm_num); have g10 := g 10 (by norm_num)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  have p1 : v x + 3 / 4 ≠ 0 := by linarith
  have p2 : v x - 1 / 4 ≠ 0 := by linarith
  simp only [sq, allHold_append, allHold_eqAdd, allHold_inv, and_assoc, h0, h1, h3, h5,
    g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, hr]
  repeat' apply And.intro
  all_goals first
    | trivial
    | ring1
    | exact one_div_mul_cancel p1
    | exact one_div_mul_cancel p2
    | exact inv_diff p1 p2 (by ring)

theorem sqVals_range {x : ℝ} (hx : 7 / 8 ≤ x ∧ x ≤ 9 / 8) : ∀ y ∈ sqVals x, InRange y := by
  obtain ⟨l, u⟩ := hx
  have e : 1 / (x - 1 / 4) - 1 / (x + 3 / 4) = 1 / ((x + 3 / 4) * (x - 1 / 4)) := by
    rw [div_sub_div _ _ (by linarith) (by linarith)]; congr 1 <;> ring
  have q1 : 65 / 64 ≤ (x + 3 / 4) * (x - 1 / 4) := by nlinarith
  have q2 : (x + 3 / 4) * (x - 1 / 4) ≤ 105 / 64 := by nlinarith
  simp only [sqVals, List.mem_cons, List.not_mem_nil, or_false, InRange, e]
  rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals first
    | (constructor <;> nlinarith)
    | (constructor
       · rw [le_div_iff₀ (by nlinarith)]; nlinarith
       · rw [div_le_iff₀ (by nlinarith)]; nlinarith)

/-! ### Products of values near `1` -/

/-- `z = x y` with helpers `h, …, h + 50`; three squares at `h + 7`, `h + 20` and `h + 34`. -/
def mul (x y z h : ℕ) : List Atom :=
  eqAdd x 5 h ++ eqAdd (h + 1) (h + 1) h ++ eqAdd y 5 (h + 2) ++ eqAdd (h + 3) (h + 3) (h + 2) ++
    eqAdd (h + 1) (h + 3) (h + 4) ++ eqAdd (h + 5) 5 (h + 4) ++ sq (h + 5) (h + 6) (h + 7) ++
    eqAdd (h + 6) 1 (h + 18) ++ sq x (h + 19) (h + 20) ++ eqAdd (h + 19) 1 (h + 31) ++
    eqAdd (h + 32) (h + 32) (h + 31) ++ sq y (h + 33) (h + 34) ++ eqAdd (h + 33) 1 (h + 45) ++
    eqAdd (h + 46) (h + 46) (h + 45) ++ eqAdd (h + 32) (h + 46) (h + 47) ++ eqAdd (h + 48) (h + 48) (h + 47) ++
    eqAdd (h + 49) (h + 48) (h + 18) ++ eqAdd (h + 49) (h + 49) (h + 50) ++ eqAdd z 1 (h + 50)

theorem mul_sound {v : ℕ → ℝ} {x y z h : ℕ} (hc : Consts v) (H : AllHold v (mul x y z h)) :
    v z = v x * v y := by
  simp only [mul, allHold_append, and_assoc] at H
  obtain ⟨E1, E2, E3, E4, E5, E6, S1, E7, S2, E8, E9, S3, E10, E11, E12, E13, E14, E15, E16⟩ := H
  have q1 := sq_sound hc S1
  have q2 := sq_sound hc S2
  have q3 := sq_sound hc S3
  obtain ⟨-, h1, -, -, -, h5, -⟩ := hc
  simp only [allHold_eqAdd, h1, h5] at E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16
  have hu : v (h + 5) = (v x + v y) / 2 := by linarith
  rw [hu] at q1
  have : v z = 2 * v (h + 6) - (v (h + 19) + v (h + 33)) / 2 := by linarith
  rw [this, q1, q2, q3]
  ring

theorem getD_skip (l₁ l₂ : List ℝ) {k : ℕ} (j : ℕ) (hk : l₁.length = k) : (l₁ ++ l₂).getD (k + j) 0 = l₂.getD j 0 := by
  subst hk; exact getD_append_right' _ _ _

/-- The helper values of `mul`. -/
noncomputable def mulVals (x y : ℝ) : List ℝ :=
  [x + 7 / 8, (x + 7 / 8) / 2, y + 7 / 8, (y + 7 / 8) / 2, (x + y) / 2 + 7 / 8, (x + y) / 2, ((x + y) / 2) ^ 2] ++
    (sqVals ((x + y) / 2) ++ ([((x + y) / 2) ^ 2 + 1 / 2, x ^ 2] ++ (sqVals x ++
    ([x ^ 2 + 1 / 2, (x ^ 2 + 1 / 2) / 2, y ^ 2] ++ (sqVals y ++
    [y ^ 2 + 1 / 2, (y ^ 2 + 1 / 2) / 2, (x ^ 2 + 1 / 2) / 2 + (y ^ 2 + 1 / 2) / 2,
      ((x ^ 2 + 1 / 2) / 2 + (y ^ 2 + 1 / 2) / 2) / 2, x * y / 2 + 1 / 4, x * y + 1 / 2])))))

@[simp] theorem mulVals_length (x y : ℝ) : (mulVals x y).length = 51 := by simp [mulVals]

theorem mulVals_sq1 (x y : ℝ) {j : ℕ} (hj : j < 11) :
    (mulVals x y).getD (7 + j) 0 = (sqVals ((x + y) / 2)).getD j 0 := by
  rw [mulVals, getD_skip _ _ _ (by simp), getD_append_left' (by simpa using hj)]

theorem mulVals_sq2 (x y : ℝ) {j : ℕ} (hj : j < 11) : (mulVals x y).getD (20 + j) 0 = (sqVals x).getD j 0 := by
  rw [mulVals, show 20 + j = 7 + (11 + (2 + j)) by omega, getD_skip _ _ _ (by simp), getD_skip _ _ _ (by simp),
    getD_skip _ _ _ (by simp), getD_append_left' (by simpa using hj)]

theorem mulVals_sq3 (x y : ℝ) {j : ℕ} (hj : j < 11) : (mulVals x y).getD (34 + j) 0 = (sqVals y).getD j 0 := by
  rw [mulVals, show 34 + j = 7 + (11 + (2 + (11 + (3 + j)))) by omega, getD_skip _ _ _ (by simp),
    getD_skip _ _ _ (by simp), getD_skip _ _ _ (by simp), getD_skip _ _ _ (by simp), getD_skip _ _ _ (by simp),
    getD_append_left' (by simpa using hj)]

theorem mul_complete {v : ℕ → ℝ} {x y z h : ℕ} (hc : Consts v) (hx : 7 / 8 ≤ v x ∧ v x ≤ 9 / 8)
    (hy : 7 / 8 ≤ v y ∧ v y ≤ 9 / 8) (hz : v z = v x * v y)
    (hh : ∀ j < 51, v (h + j) = (mulVals (v x) (v y)).getD j 0) : AllHold v (mul x y z h) := by
  have g : ∀ j < 51, v (h + j) = (mulVals (v x) (v y)).getD j 0 := hh
  have val : ∀ j (hj : j < 51), v (h + j) = (mulVals (v x) (v y)).getD j 0 := g
  have g0 := val 0 (by norm_num); have g1 := val 1 (by norm_num); have g2 := val 2 (by norm_num)
  have g3 := val 3 (by norm_num); have g4 := val 4 (by norm_num); have g5 := val 5 (by norm_num)
  have g6 := val 6 (by norm_num); have g18 := val 18 (by norm_num); have g19 := val 19 (by norm_num)
  have g31 := val 31 (by norm_num); have g32 := val 32 (by norm_num); have g33 := val 33 (by norm_num)
  have g45 := val 45 (by norm_num); have g46 := val 46 (by norm_num); have g47 := val 47 (by norm_num)
  have g48 := val 48 (by norm_num); have g49 := val 49 (by norm_num); have g50 := val 50 (by norm_num)
  simp only [mulVals, sqVals, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    Nat.add_zero] at g0 g1 g2 g3 g4 g5 g6 g18 g19 g31 g32 g33 g45 g46 g47 g48 g49 g50
  have s1 : AllHold v (sq (h + 5) (h + 6) (h + 7)) := by
    refine sq_complete hc (by rw [g5]; constructor <;> linarith) (by rw [g6, g5]) fun j hj => ?_
    rw [g5, add_assoc, g (7 + j) (by omega), mulVals_sq1 _ _ hj]
  have s2 : AllHold v (sq x (h + 19) (h + 20)) := by
    refine sq_complete hc hx g19 fun j hj => ?_
    rw [add_assoc, g (20 + j) (by omega), mulVals_sq2 _ _ hj]
  have s3 : AllHold v (sq y (h + 33) (h + 34)) := by
    refine sq_complete hc hy g33 fun j hj => ?_
    rw [add_assoc, g (34 + j) (by omega), mulVals_sq3 _ _ hj]
  obtain ⟨-, h1, -, -, -, h5, -⟩ := hc
  simp only [mul, allHold_append, and_assoc, s1, s2, s3, true_and, and_true, allHold_eqAdd, h1, h5, g0, g1, g2,
    g3, g4, g5, g6, g18, g19, g31, g32, g33, g45, g46, g47, g48, g49, g50, hz]
  repeat' apply And.intro
  all_goals ring1

theorem mulVals_range {x y : ℝ} (hx : 7 / 8 ≤ x ∧ x ≤ 9 / 8) (hy : 7 / 8 ≤ y ∧ y ≤ 9 / 8) :
    ∀ w ∈ mulVals x y, InRange w := by
  obtain ⟨xl, xu⟩ := hx; obtain ⟨yl, yu⟩ := hy
  have r1 := sqVals_range (x := (x + y) / 2) (by constructor <;> linarith)
  have r2 := sqVals_range (x := x) ⟨xl, xu⟩
  have r3 := sqVals_range (x := y) ⟨yl, yu⟩
  intro w hw
  simp only [mulVals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hw
  any_goals (constructor <;> nlinarith)
  rcases hw with hw | hw
  · exact r1 w hw
  rcases hw with (rfl | rfl) | hw
  any_goals (constructor <;> nlinarith)
  rcases hw with hw | hw
  · exact r2 w hw
  rcases hw with (rfl | rfl | rfl) | hw
  any_goals (constructor <;> nlinarith)
  rcases hw with hw | (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact r3 w hw
  all_goals constructor <;> nlinarith

/-! ### Small values

A small value `x ∈ [-1/8, 1/8]` is stored as `x + 7/8`. -/

/-- Small product: `c - 7/8 = (a - 7/8) (b - 7/8)`, helpers `h, …, h + 60`, a product at `h + 7`. -/
def smul (a b c h : ℕ) : List Atom :=
  eqAdd a b h ++ eqAdd (h + 1) 5 h ++ eqAdd a 0 (h + 2) ++ eqAdd (h + 3) 5 (h + 2) ++ eqAdd b 0 (h + 4) ++
    eqAdd (h + 5) 5 (h + 4) ++ mul (h + 3) (h + 5) (h + 6) (h + 7) ++ eqAdd (h + 6) 1 (h + 58) ++
    eqAdd (h + 59) (h + 1) (h + 58) ++ eqAdd (h + 59) 0 (h + 60) ++ eqAdd c 3 (h + 60)

theorem smul_sound {v : ℕ → ℝ} {a b c h : ℕ} (hc : Consts v) (H : AllHold v (smul a b c h)) :
    v c - 7 / 8 = (v a - 7 / 8) * (v b - 7 / 8) := by
  simp only [smul, allHold_append, and_assoc] at H
  obtain ⟨E1, E2, E3, E4, E5, E6, M, E7, E8, E9, E10⟩ := H
  have q := mul_sound hc M
  obtain ⟨h0, h1, -, h3, -, h5, -⟩ := hc
  simp only [allHold_eqAdd, h0, h1, h3, h5] at E1 E2 E3 E4 E5 E6 E7 E8 E9 E10
  have e3 : v (h + 3) = v a + 1 / 8 := by linarith
  have e5 : v (h + 5) = v b + 1 / 8 := by linarith
  rw [e3, e5] at q
  have : v c = v (h + 6) + 1 / 2 - (v a + v b - 7 / 8) + 1 / 4 := by linarith
  rw [this, q]
  ring

/-- The helper values of `smul`, for the small values `x` and `y`. -/
noncomputable def smulVals (x y : ℝ) : List ℝ :=
  [x + y + 7 / 4, x + y + 7 / 8, x + 15 / 8, x + 1, y + 15 / 8, y + 1, (x + 1) * (y + 1)] ++
    (mulVals (x + 1) (y + 1) ++ [(x + 1) * (y + 1) + 1 / 2, x * y + 5 / 8, x * y + 13 / 8])

@[simp] theorem smulVals_length (x y : ℝ) : (smulVals x y).length = 61 := by simp [smulVals]

/-- Small values. -/
def Small (y : ℝ) : Prop := -1 / 8 ≤ y - 7 / 8 ∧ y - 7 / 8 ≤ 1 / 8

theorem smul_complete {v : ℕ → ℝ} {a b c h : ℕ} (hc : Consts v) (ha : Small (v a)) (hb : Small (v b))
    (hcv : v c - 7 / 8 = (v a - 7 / 8) * (v b - 7 / 8))
    (hh : ∀ j < 61, v (h + j) = (smulVals (v a - 7 / 8) (v b - 7 / 8)).getD j 0) : AllHold v (smul a b c h) := by
  have val : ∀ j (hj : j < 61), v (h + j) = (smulVals (v a - 7 / 8) (v b - 7 / 8)).getD j 0 := hh
  have g0 := val 0 (by norm_num); have g1 := val 1 (by norm_num); have g2 := val 2 (by norm_num)
  have g3 := val 3 (by norm_num); have g4 := val 4 (by norm_num); have g5 := val 5 (by norm_num)
  have g6 := val 6 (by norm_num); have g58 := val 58 (by norm_num); have g59 := val 59 (by norm_num)
  have g60 := val 60 (by norm_num)
  simp only [smulVals, mulVals, sqVals, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, Nat.add_zero] at g0 g1 g2 g3 g4 g5 g6 g58 g59 g60
  obtain ⟨al, au⟩ := ha; obtain ⟨bl, bu⟩ := hb
  have m : AllHold v (mul (h + 3) (h + 5) (h + 6) (h + 7)) := by
    refine mul_complete hc (by rw [g3]; constructor <;> linarith) (by rw [g5]; constructor <;> linarith)
      (by rw [g6, g3, g5]) fun j hj => ?_
    rw [add_assoc, val (7 + j) (by omega), smulVals, getD_skip _ _ _ (by simp),
      getD_append_left' (by simpa using hj), g3, g5]
  obtain ⟨h0, h1, -, h3, -, h5, -⟩ := hc
  have hc' : v c = (v a - 7 / 8) * (v b - 7 / 8) + 7 / 8 := by linarith
  simp only [smul, allHold_append, and_assoc, m, and_true, allHold_eqAdd, h0, h1, h3, h5, g0, g1, g2,
    g3, g4, g5, g6, g58, g59, g60, hc']
  repeat' apply And.intro
  all_goals ring1

theorem smulVals_range {x y : ℝ} (hx : -1 / 8 ≤ x ∧ x ≤ 1 / 8) (hy : -1 / 8 ≤ y ∧ y ≤ 1 / 8) :
    ∀ w ∈ smulVals x y, InRange w := by
  obtain ⟨xl, xu⟩ := hx; obtain ⟨yl, yu⟩ := hy
  have r := mulVals_range (x := x + 1) (y := y + 1) (by constructor <;> linarith) (by constructor <;> linarith)
  intro w hw
  simp only [smulVals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hw | (rfl | rfl | rfl)
  any_goals (constructor <;> nlinarith)
  exact r w hw

/-- Small sum: `c - 7/8 = (a - 7/8) + (b - 7/8)`, helper `h`. -/
def sadd (a b c h : ℕ) : List Atom := eqAdd a b h ++ eqAdd c 5 h

theorem sadd_sound {v : ℕ → ℝ} {a b c h : ℕ} (hc : Consts v) (H : AllHold v (sadd a b c h)) :
    v c - 7 / 8 = (v a - 7 / 8) + (v b - 7 / 8) := by
  simp only [sadd, allHold_append, allHold_eqAdd, hc.2.2.2.2.2.1] at H
  linarith

theorem sadd_complete {v : ℕ → ℝ} {a b c h : ℕ} (hc : Consts v)
    (hcv : v c - 7 / 8 = (v a - 7 / 8) + (v b - 7 / 8)) (hh : v h = v a + v b) : AllHold v (sadd a b c h) := by
  rw [sadd, allHold_append, allHold_eqAdd, allHold_eqAdd, hc.2.2.2.2.2.1, hh]
  constructor <;> linarith

/-- Copy: `b = a`, helper `h`. -/
def copy (a b h : ℕ) : List Atom := inv a h ++ inv h b

theorem copy_sound {v : ℕ → ℝ} {a b h : ℕ} (H : AllHold v (copy a b h)) : v b = v a := by
  simp only [copy, allHold_append, allHold_inv] at H
  have : v h ≠ 0 := by rintro e; rw [e] at H; simp at H
  have e1 : v a = 1 / v h := by field_simp; linarith [H.1]
  have e2 : v b = 1 / v h := by field_simp; linarith [H.2]
  rw [e1, e2]

theorem copy_complete {v : ℕ → ℝ} {a b h : ℕ} (hb : v b = v a) (ha : v a ≠ 0) (hh : v h = 1 / v a) :
    AllHold v (copy a b h) := by
  simp only [copy, allHold_append, allHold_inv, hb, hh]
  constructor <;> field_simp

theorem inRange_inv {y : ℝ} (h : InRange y) : InRange (1 / y) := by
  obtain ⟨l, u⟩ := h
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Negation of a small value: `b - 7/8 = -(a - 7/8)`. -/
def neg (a b : ℕ) : List Atom := eqAdd a b 4

theorem neg_sound {v : ℕ → ℝ} {a b : ℕ} (hc : Consts v) (H : AllHold v (neg a b)) :
    v b - 7 / 8 = -(v a - 7 / 8) := by
  simp only [neg, allHold_eqAdd, hc.2.2.2.2.1] at H
  linarith

theorem neg_complete {v : ℕ → ℝ} {a b : ℕ} (hc : Consts v) (hb : v b - 7 / 8 = -(v a - 7 / 8)) :
    AllHold v (neg a b) := by
  simp only [neg, allHold_eqAdd, hc.2.2.2.2.1]
  linarith

end Doors.ETR