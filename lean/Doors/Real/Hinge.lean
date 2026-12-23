import Doors.Real.Interface

/-!
# The turning triangle

The two arms `armP` and `armQ` of an inversion tile lie on one side of the turning triangle. Some
rotation avoids both of them if and only if the pushes satisfy a condition on their product.
-/

namespace Doors.Real

/-- The corners of the turning triangle with the pivot `O`; `c` and `s` are the cosine and sine. -/
noncomputable def hingeCorners (O : Plane) (c s : ℝ) : Plane × Plane × Plane :=
  ((O.1 + (-11 * c + 11 * s), O.2 + (-11 * s - 11 * c)), (O.1 + (-11 * c - 11 * s), O.2 + (-11 * s + 11 * c)),
    (O.1 + (11 * c + 11 * s), O.2 + (11 * s - 11 * c)))

/-- The turning triangle with the pivot `O`. -/
def hingeTriangle (O : ℤ × ℤ) : Triangle :=
  ⟨(O.1 - 11, O.2 - 11), (O.1 - 11, O.2 + 11), (O.1 + 11, O.2 - 11)⟩

theorem hingeTriangle_valid (O : ℤ × ℤ) : (hingeTriangle O).Valid := by
  have h1 : (hingeTriangle O).p - (hingeTriangle O).apex = (0, 22) := by
    simp only [hingeTriangle, Prod.mk_sub_mk, Prod.mk.injEq]; constructor <;> ring
  have h2 : (hingeTriangle O).q - (hingeTriangle O).apex = (22, 0) := by
    simp only [hingeTriangle, Prod.mk_sub_mk, Prod.mk.injEq]; constructor <;> ring
  simp only [Triangle.Valid, h1, h2]
  decide

theorem rotated_hinge (O : ℤ × ℤ) (θ : ℝ) :
    rotated (hingeTriangle O) θ = tri (hingeCorners (O.1, O.2) (Real.cos θ) (Real.sin θ)) := by
  rw [rotated_eq]
  congr 1
  simp only [Item.corners, rotItem, Corner.val, rotCorner, Form.val, hingeTriangle, hingeCorners, Prod.mk.injEq]
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem hinge_rightIsosceles (O : Plane) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : RightIsosceles (hingeCorners O c s) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hingeCorners, Prod.fst_sub, Prod.snd_sub] <;> nlinarith

/-- Points near the pivot and on the right side lie in the interior. -/
theorem mem_interior_hinge {O : Plane} {c s x y : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h1 : 0 < (s - c) * x + (-s - c) * y)
    (h2 : x ^ 2 + y ^ 2 < 121) : ((O.1 + x, O.2 + y) : Plane) ∈ interior (tri (hingeCorners O c s)) := by
  rw [mem_interior]
  refine ⟨{p | 0 < (s - c) * (p.1 - O.1) + (-s - c) * (p.2 - O.2) ∧ (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 < 121}, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨g1, g2⟩
    simp only at g1 g2
    set a' := a - O.1 with ha
    set b' := b - O.2 with hb
    -- the coordinates before the rotation
    set v := c * a' + s * b' with hv
    set w := -s * a' + c * b' with hw
    have e : v ^ 2 + w ^ 2 = a' ^ 2 + b' ^ 2 := by
      rw [hv, hw]; linear_combination (a' ^ 2 + b' ^ 2) * h
    have e1 : a' = c * v - s * w := by rw [hv, hw]; linear_combination (-a') * h
    have e2 : b' = s * v + c * w := by rw [hv, hw]; linear_combination (-b') * h
    have k1 : -11 < v := by nlinarith [sq_nonneg w]
    have k2 : -11 < w := by nlinarith [sq_nonneg v]
    have k3 : v + w < 0 := by rw [hv, hw]; linarith
    have key := (convex_convexHull ℝ ({(hingeCorners O c s).1, (hingeCorners O c s).2.1,
      (hingeCorners O c s).2.2} : Set Plane)).sum_mem (t := Finset.univ)
      (w := ![-(v + w) / 22, (w + 11) / 22, (v + 11) / 22])
      (z := ![(hingeCorners O c s).1, (hingeCorners O c s).2.1, (hingeCorners O c s).2.2]) ?_ ?_ ?_
    · refine Set.mem_of_eq_of_mem ?_ key
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hingeCorners,
        Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      have e1' : a = O.1 + (c * v - s * w) := by linarith
      have e2' : b = O.2 + (s * v + c * w) := by linarith
      ext
      · simp only; rw [e1']; ring
      · simp only; rw [e2']; ring
    · intro i _
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
      ring
    · intro i _
      apply subset_convexHull
      fin_cases i <;> simp
  · have c1 : Continuous fun p : Plane => (s - c) * (p.1 - O.1) + (-s - c) * (p.2 - O.2) := by fun_prop
    have c2 : Continuous fun p : Plane => (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 := by fun_prop
    exact (isOpen_lt (continuous_const (y := (0 : ℝ))) c1).inter (isOpen_lt c2 (continuous_const (y := (121 : ℝ))))
  · simpa using ⟨h1, h2⟩

/-- A triangle that is disjoint from the turning triangle has no points near the pivot on its side. -/
theorem side_of_disjoint {O : Plane} {c s x y : ℝ} (h : c ^ 2 + s ^ 2 = 1) {t : Plane × Plane × Plane}
    (ht : RightIsosceles t) (hd : Disjoint (interior (tri t)) (interior (tri (hingeCorners O c s))))
    (hp : ((O.1 + x, O.2 + y) : Plane) ∈ tri t) (h2 : x ^ 2 + y ^ 2 < 121) :
    (s - c) * x + (-s - c) * y ≤ 0 := by
  by_contra h1
  have hi := mem_interior_hinge (O := O) h (not_le.1 h1) h2
  have hcl : ((O.1 + x, O.2 + y) : Plane) ∈ closure (interior (tri t)) := by
    rw [tri, (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior (tri_nonempty_interior ht)]
    exact subset_closure hp
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hcl _ isOpen_interior hi
  exact Set.disjoint_left.1 hd hz2 hz1

theorem hinge_inBox (O : ℤ × ℤ) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    InBox (hingeCorners (O.1, O.2) c s) O (-16, 16, -16, 16) := by
  have a1 : -16 ≤ 11 * (c + s) ∧ 11 * (c + s) ≤ 16 := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c - s)]) (by norm_num))
  have a2 : -16 ≤ 11 * (c - s) ∧ 11 * (c - s) ≤ 16 := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c + s)]) (by norm_num))
  intro p hp
  simp only [hingeCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  push_cast
  rcases hp with rfl | rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith

/-- For every slope `m`, some rotation has the turning triangle below the line of slope `-m`. -/
theorem exists_rotation (m : ℝ) : ∃ θ : ℝ, ∀ (O : Plane) (t : Plane × Plane × Plane),
    (∀ p ∈ ({t.1, t.2.1, t.2.2} : Set Plane), 0 ≤ m * (p.1 - O.1) + (p.2 - O.2)) →
      Separated (hingeCorners O (Real.cos θ) (Real.sin θ)) t := by
  have hm : 0 < 1 + m ^ 2 := by positivity
  set k := √(2 / (1 + m ^ 2)) with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k ^ 2 * (1 + m ^ 2) = 2 := by
    rw [hk, Real.sq_sqrt (by positivity)]; field_simp
  have hu : (k * (1 + m) / 2) ^ 2 + (k * (1 - m) / 2) ^ 2 = 1 := by linear_combination hk2 / 2
  obtain ⟨θ, h1, h2⟩ : ∃ θ : ℝ, Real.cos θ = k * (1 + m) / 2 ∧ Real.sin θ = k * (1 - m) / 2 := by
    set z : ℂ := ⟨k * (1 + m) / 2, k * (1 - m) / 2⟩ with hz
    have hn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      simp only [hz]
      linear_combination hu
    have h0 : z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hn
      exact zero_ne_one hn
    exact ⟨Complex.arg z, by rw [Complex.cos_arg h0, hn, div_one], by rw [Complex.sin_arg, hn, div_one]⟩
  refine ⟨θ, fun O t h => ⟨-(k * m), -k, -(k * m) * O.1 + -k * O.2, by nlinarith, ?_, fun p hp => ?_⟩⟩
  · intro p hp
    simp only [hingeCorners, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2] at hp
    rcases hp with rfl | rfl | rfl <;> simp only <;> nlinarith
  · nlinarith [mul_nonneg hk0 (h p hp)]

/-! ### The arms -/

/-- The pivot in the tile. -/
def pivot (ge : Bool) : ℤ × ℤ := (40, if ge = true then 44 else 56)

/-- The two arms avoid the turning triangle. -/
theorem arms_le {c s a b : ℝ} (h : c ^ 2 + s ^ 2 = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : (s - c) * (-1 - a) + (-s - c) * 2 ≤ 0) (h2 : (s - c) * 2 + (-s - c) * (-1 - b) ≤ 0)
    (h3 : (s - c) * (1 / 4) + (-s - c) * (13 / 4 + a) ≤ 0) : (1 + a) * (1 + b) ≤ 4 := by
  by_contra hc
  have hc := not_le.1 hc
  set n := s - c with hn
  set m := -s - c with hm
  have e : n ^ 2 + m ^ 2 = 2 := by rw [hn, hm]; linear_combination 2 * h
  have hn0 : 0 ≤ n := by
    by_contra hneg
    have : n * ((1 + a) * (1 + b) - 4) < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) (by linarith)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + b) (by linarith : 0 ≤ (1 + a) * n - 2 * m)]
  have hm0 : 0 ≤ m := by nlinarith
  have hm1 : m = 0 := by nlinarith
  have hn1 : n = 0 := by nlinarith
  rw [hm1, hn1] at e
  norm_num at e

/-- The two arms avoid the turning triangle. -/
theorem arms_ge {c s a b : ℝ} (h : c ^ 2 + s ^ 2 = 1) (ha : a ≤ 7) (hb : b ≤ 7)
    (h1 : (s - c) * (-2) + (-s - c) * (8 - a) ≤ 0) (h2 : (s - c) * (8 - b) + (-s - c) * (-2) ≤ 0)
    (h3 : (s - c) * (1 / 4) + (-s - c) * (41 / 4 - a) ≤ 0) : 4 ≤ (8 - a) * (8 - b) := by
  by_contra hc
  have hc := not_le.1 hc
  set n := s - c with hn
  set m := -s - c with hm
  have e : n ^ 2 + m ^ 2 = 2 := by rw [hn, hm]; linear_combination 2 * h
  have hn0 : 0 ≤ n := by
    by_contra hneg
    have : n * (4 - (8 - a) * (8 - b)) < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) (by linarith)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 8 - a) (by linarith : 0 ≤ 2 * m - (8 - b) * n)]
  have hm0 : 0 ≤ m := by nlinarith
  have hm1 : m = 0 := by nlinarith
  have hn1 : n = 0 := by nlinarith
  rw [hm1, hn1] at e
  norm_num at e

/-- What the inversion tiles enforce. -/
def Product (ge : Bool) (p q : ℝ) : Prop :=
  if ge = true then 4 ≤ (8 - p) * (8 - q) else (1 + p) * (1 + q) ≤ 4

/-- Points of the hypotenuse. -/
theorem hyp_mem {x y : ℝ} {l : ℤ × ℤ} {μ a b : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (ha : a = x + (1 - μ) * l.1)
    (hb : b = y + μ * l.2) : ((a, b) : Plane) ∈ tri (axisCorners x y l) := by
  have e1 : ((x + l.1, y) : Plane) ∈ tri (axisCorners x y l) := subset_convexHull _ _ (by simp [axisCorners])
  have e2 : ((x, y + l.2) : Plane) ∈ tri (axisCorners x y l) := subset_convexHull _ _ (by simp [axisCorners])
  have := (convex_convexHull ℝ _ : Convex ℝ (tri (axisCorners x y l))) e1 e2 (sub_nonneg.2 h1) h0 (by ring)
  refine Set.mem_of_eq_of_mem ?_ this
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ha, hb, Prod.mk.injEq]
  constructor <;> ring

/-- **The turning triangle enforces the condition on the product.** -/
theorem Fits.product {ge : Bool} {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.inv ge) o w) {θ : ℝ}
    (hd : ∀ i < (pieces (.inv ge)).length, Disjoint (interior (tri ((pieceAt (.inv ge) i).corners o (w i))))
      (interior (rotated (hingeTriangle (o + pivot ge)) θ))) :
    Product ge (inPush (.inv ge) w .R) (inPush (.inv ge) w .L) := by
  obtain ⟨f1, f2⟩ := h.fact
  have hcs := Real.cos_sq_add_sin_sq θ
  simp only [rotated_hinge] at hd
  cases ge
  · simp only [armP, armQ, Bool.false_eq_true, ite_false, Lane.push] at f1 f2
    have r9 := h.1 9 (by decide +kernel)
    have r14 := h.1 14 (by decide +kernel)
    have z9 := h.zero_y (i := 9) (by decide +kernel) (by decide +kernel)
    have z14 := h.zero_x (i := 14) (by decide +kernel) (by decide +kernel)
    have d9 := hd 9 (by decide +kernel)
    have d14 := hd 14 (by decide +kernel)
    have p9 : pieceAt (.inv false) 9 = ⟨32, 72, 14, -14, some (0, true), none⟩ := by decide +kernel
    have p14 : pieceAt (.inv false) 14 = ⟨42, 48, 6, 6, none, some (2, true)⟩ := by decide +kernel
    rw [p9] at r9 d9
    rw [p14] at r14 d14
    obtain ⟨⟨a1, a2⟩, -⟩ := r9
    obtain ⟨-, b1, b2⟩ := r14
    simp only [ran, Nat.cast_ofNat] at a2 b2
    have t9 : RightIsosceles (Piece.corners ⟨32, 72, 14, -14, some (0, true), none⟩ o (w 9)) :=
      Legs.rightIsosceles (by decide) _ _
    have t14 : RightIsosceles (Piece.corners ⟨42, 48, 6, 6, none, some (2, true)⟩ o (w 14)) :=
      Legs.rightIsosceles (by decide) _ _
    have k1 := side_of_disjoint hcs (x := -1 - (7 - (w 9).1)) (y := 2) t9 d9 (by
      refine hyp_mem (μ := 1) (by norm_num) (by norm_num) ?_ ?_ <;>
        simp [Piece.leg, pivot, z9] <;> ring) (by nlinarith)
    have k2 := side_of_disjoint hcs (x := 2) (y := -1 - (7 - (w 14).2)) t14 d14 (by
      refine subset_convexHull _ _ (Or.inl ?_)
      simp only [Piece.corners, axisCorners, Prod.mk.injEq]
      constructor <;> simp [pivot, z14] <;> ring) (by nlinarith)
    have k3 := side_of_disjoint hcs (x := 1 / 4) (y := 13 / 4 + (7 - (w 9).1)) t9 d9 (by
      refine hyp_mem (μ := 1 - (5 / 4 + (7 - (w 9).1)) / 14) (by linarith) (by linarith) ?_ ?_ <;>
        simp [Piece.leg, pivot, z9] <;> ring) (by nlinarith)
    have key := arms_le hcs (by linarith) (by linarith) k1 k2 k3
    simp only [Product, Bool.false_eq_true, ite_false]
    have q0 := (h.1 0 (by decide +kernel)).1.1
    have q1 := (h.1 1 (by decide +kernel)).1.2
    rw [show ran (pieceAt (.inv false) 1).sx = 7 from by decide +kernel, Nat.cast_ofNat] at q1
    have e0 : inPush (.inv false) w .R = (w 0).1 := by
      rw [inPush, show inIdx (.inv false) .R = 0 from by decide +kernel, Lane.push]
    have e1 : inPush (.inv false) w .L = 7 - (w 1).1 := by
      rw [inPush, show inIdx (.inv false) .L = 1 from by decide +kernel, Lane.push]
    refine (mul_le_mul (by linarith) (by linarith) (by rw [e1]; linarith) (by linarith)).trans key
  · simp only [armP, armQ, ite_true, Lane.push] at f1 f2
    have r9 := h.1 5 (by decide +kernel)
    have r14 := h.1 7 (by decide +kernel)
    have z9 := h.zero_x (i := 5) (by decide +kernel) (by decide +kernel)
    have z14 := h.zero_y (i := 7) (by decide +kernel) (by decide +kernel)
    have d9 := hd 5 (by decide +kernel)
    have d14 := hd 7 (by decide +kernel)
    have p9 : pieceAt (.inv true) 5 = ⟨38, 65, 20, -20, none, some (0, true)⟩ := by decide +kernel
    have p14 : pieceAt (.inv true) 7 = ⟨65, 42, -24, 24, some (2, true), none⟩ := by decide +kernel
    rw [p9] at r9 d9
    rw [p14] at r14 d14
    obtain ⟨-, a1, a2⟩ := r9
    obtain ⟨⟨b1, b2⟩, -⟩ := r14
    simp only [ran, Nat.cast_ofNat] at a2 b2
    have t9 : RightIsosceles (Piece.corners ⟨38, 65, 20, -20, none, some (0, true)⟩ o (w 5)) :=
      Legs.rightIsosceles (by decide) _ _
    have t14 : RightIsosceles (Piece.corners ⟨65, 42, -24, 24, some (2, true), none⟩ o (w 7)) :=
      Legs.rightIsosceles (by decide) _ _
    have k1 := side_of_disjoint hcs (x := -2) (y := 8 - (7 - (w 5).2)) t9 d9 (by
      refine hyp_mem (μ := 1) (by norm_num) (by norm_num) ?_ ?_ <;>
        simp [Piece.leg, pivot, z9] <;> ring) (by nlinarith)
    have k2 := side_of_disjoint hcs (x := 8 - (7 - (w 7).1)) (y := -2) t14 d14 (by
      refine hyp_mem (μ := 0) (by norm_num) (by norm_num) ?_ ?_ <;>
        simp [Piece.leg, pivot, z14] <;> ring) (by nlinarith)
    have k3 := side_of_disjoint hcs (x := 1 / 4) (y := 41 / 4 - (7 - (w 5).2)) t9 d9 (by
      refine hyp_mem (μ := 1 - (9 / 4) / 20) (by norm_num) (by norm_num) ?_ ?_ <;>
        simp [Piece.leg, pivot, z9] <;> ring) (by nlinarith)
    have key := arms_ge hcs (by linarith) (by linarith) k1 k2 k3
    simp only [Product, ite_true]
    have g1 : 1 ≤ 8 - (7 - (w 5).2) := by linarith
    have g2 : 1 ≤ 8 - (7 - (w 7).1) := by linarith
    nlinarith [mul_le_mul (by linarith : 8 - (7 - (w 5).2) ≤ 8 - inPush (.inv true) w .R)
      (by linarith : 8 - (7 - (w 7).1) ≤ 8 - inPush (.inv true) w .L) (by linarith) (by linarith)]

/-! ### The rotation for a solution -/

/-- The pieces next to the turning triangle. -/
def nearby (ge : Bool) : List ℕ := if ge = true then [5, 7] else [5, 6, 7, 8, 9, 12, 13, 14]

theorem off_pivot : ∀ ge : Bool, ∀ i < (pieces (.inv ge)).length, i ∈ nearby ge ∨
    (pieceAt (.inv ge) i).box.Off ((pivot ge).1 - 16, (pivot ge).1 + 16, (pivot ge).2 - 16, (pivot ge).2 + 16) := by
  decide +kernel

/-- The slope of the line between the turning triangle and the arms. -/
noncomputable def slope (ge : Bool) (p q : ℝ) : ℝ := if ge = true then (8 - p) / 2 else (1 + q) / 2

theorem nearby_side {ge : Bool} {t : Fin 3 → ℝ} (ht : ∀ v, 0 ≤ t v ∧ t v ≤ 7) (hp : Product ge (t 0) (t 2)) {i : ℕ}
    (hi : i ∈ nearby ge) {o : ℤ × ℤ} :
    let c := (pieceAt (.inv ge) i).corners o ((pieceAt (.inv ge) i).shiftAt t)
    ∀ p ∈ ({c.1, c.2.1, c.2.2} : Set Plane),
      0 ≤ slope ge (t 0) (t 2) * (p.1 - ((o + pivot ge).1 : ℝ)) + (p.2 - ((o + pivot ge).2 : ℝ)) := by
  obtain ⟨a0, a1⟩ := ht 0
  obtain ⟨b0, b1⟩ := ht 2
  cases ge
  · simp only [Product, Bool.false_eq_true, ite_false] at hp
    simp only [nearby, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [slope, Bool.false_eq_true, ite_false, pieceAt, pieces, List.getD_cons_succ, List.getD_cons_zero,
        Piece.corners, axisCorners, Piece.leg, Piece.shiftAt, sval, pivot, Set.mem_insert_iff,
        Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Prod.fst_add, Prod.snd_add] <;>
      push_cast <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 b1), mul_nonneg a0 b0,
        mul_nonneg (sub_nonneg.2 a1) b0]
  · simp only [Product, ite_true] at hp
    simp only [nearby, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
      simp only [slope, ite_true, pieceAt, pieces, List.getD_cons_succ, List.getD_cons_zero,
        Piece.corners, axisCorners, Piece.leg, Piece.shiftAt, sval, pivot, Set.mem_insert_iff,
        Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Prod.fst_add, Prod.snd_add] <;>
      push_cast <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 b1), mul_nonneg a0 b0,
        mul_nonneg (sub_nonneg.2 a1) b0]

/-- If the condition on the product holds, then some rotation avoids all pieces of the tile. -/
theorem exists_hinge {ge : Bool} {t : Fin 3 → ℝ} (ht : ∀ v, 0 ≤ t v ∧ t v ≤ 7) (hp : Product ge (t 0) (t 2)) :
    ∃ θ : ℝ, ∀ (o : ℤ × ℤ), ∀ i < (pieces (.inv ge)).length,
      Separated (hingeCorners (((o + pivot ge).1 : ℝ), ((o + pivot ge).2 : ℝ)) (Real.cos θ) (Real.sin θ))
        ((pieceAt (.inv ge) i).corners o ((pieceAt (.inv ge) i).shiftAt t)) := by
  obtain ⟨θ, hθ⟩ := exists_rotation (slope ge (t 0) (t 2))
  refine ⟨θ, fun o i hi => ?_⟩
  rcases off_pivot ge i hi with h | h
  · exact hθ _ _ (nearby_side ht hp h)
  · refine separated_of_box (hinge_inBox (o + pivot ge) (Real.cos_sq_add_sin_sq θ))
      (Piece.inBox _ o (Piece.allowed_shiftAt _ ht)) ?_
    simp only [Box.Off] at h
    simp only [Prod.fst_add, Prod.snd_add]
    omega

end Doors.Real
