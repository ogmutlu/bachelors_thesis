import Doors.Real.AxisTri

/-!
# Movable pieces

A piece is an axis-parallel triangle that may be shifted by `0, …, 7` to the right or up. In a
solution its shift is a value `t v` or `7 - t v`, where `v` is one of the at most three values of its
tile. Two tests in integer arithmetic:

* `Piece.sepOk`: with these shifts, the pieces are disjoint for all values (or under a side condition);
* `Piece.contactOk`: for arbitrary shifts, disjointness implies a linear inequality.
-/

namespace Doors.Real

/-- A movable triangle: the right angle in the lowest position, the signed catheti, and the shifts. -/
structure Piece where
  /-- The right angle, horizontally. -/
  ax : ℤ
  /-- The right angle, vertically. -/
  ay : ℤ
  /-- The horizontal cathetus. -/
  lx : ℤ
  /-- The vertical cathetus. -/
  ly : ℤ
  /-- The value of the horizontal shift; `true` means `7 - t`. -/
  sx : Option (Fin 3 × Bool)
  /-- The value of the vertical shift. -/
  sy : Option (Fin 3 × Bool)
  deriving DecidableEq, Repr

/-- The largest shift. -/
def ran : Option (Fin 3 × Bool) → ℕ
  | none => 0
  | some _ => 7

/-- The shift that belongs to the values `t`. -/
def sval (t : Fin 3 → ℝ) : Option (Fin 3 × Bool) → ℝ
  | none => 0
  | some (v, false) => t v
  | some (v, true) => 7 - t v

theorem sval_mem {t : Fin 3 → ℝ} (ht : ∀ v, 0 ≤ t v ∧ t v ≤ 7) (s : Option (Fin 3 × Bool)) :
    0 ≤ sval t s ∧ sval t s ≤ ran s := by
  rcases s with _ | ⟨v, _ | _⟩
  · simp [sval, ran]
  · simpa [sval, ran] using ht v
  · have := ht v
    constructor <;> simp [sval, ran] <;> linarith

namespace Piece

/-- The catheti. -/
def leg (A : Piece) : ℤ × ℤ := (A.lx, A.ly)

/-- The corners in the tile with the lower left corner `o` and with the shift `u`. -/
def corners (A : Piece) (o : ℤ × ℤ) (u : Plane) : Plane × Plane × Plane :=
  axisCorners (o.1 + A.ax + u.1) (o.2 + A.ay + u.2) A.leg

/-- The shift is allowed. -/
def Allowed (A : Piece) (u : Plane) : Prop := (0 ≤ u.1 ∧ u.1 ≤ ran A.sx) ∧ 0 ≤ u.2 ∧ u.2 ≤ ran A.sy

/-- The shift that belongs to the values `t`. -/
def shiftAt (A : Piece) (t : Fin 3 → ℝ) : Plane := (sval t A.sx, sval t A.sy)

theorem allowed_shiftAt (A : Piece) {t : Fin 3 → ℝ} (ht : ∀ v, 0 ≤ t v ∧ t v ≤ 7) : A.Allowed (A.shiftAt t) :=
  ⟨sval_mem ht _, sval_mem ht _⟩

/-- The two pieces have disjoint interiors. -/
def Apart (A : Piece) (o : ℤ × ℤ) (u : Plane) (B : Piece) (o' : ℤ × ℤ) (w : Plane) : Prop :=
  Disjoint (interior (tri (A.corners o u))) (interior (tri (B.corners o' w)))

theorem apart_iff {A B : Piece} (hA : Legs A.leg) (hB : Legs B.leg) {o o' : ℤ × ℤ} {u w : Plane} :
    A.Apart o u B o' w ↔ Separated (A.corners o u) (B.corners o' w) := by
  exact disjoint_interior_iff (hA.rightIsosceles _ _) (hB.rightIsosceles _ _)

/-! ### Values -/

/-- A linear form in the three values. -/
abbrev LForm := ℤ × (ℤ × ℤ × ℤ)

/-- The value of a linear form. -/
def evalForm (f : LForm) (t : Fin 3 → ℝ) : ℝ := f.1 + (f.2.1 * t 0 + f.2.2.1 * t 1 + f.2.2.2 * t 2)

/-- The multiple `k` of a shift. -/
def shiftForm (k : ℤ) : Option (Fin 3 × Bool) → LForm
  | none => (0, 0, 0, 0)
  | some (v, false) => (0, if v = 0 then k else 0, if v = 1 then k else 0, if v = 2 then k else 0)
  | some (v, true) => (7 * k, if v = 0 then -k else 0, if v = 1 then -k else 0, if v = 2 then -k else 0)

theorem eval_shiftForm (k : ℤ) (s : Option (Fin 3 × Bool)) (t : Fin 3 → ℝ) :
    evalForm (shiftForm k s) t = k * sval t s := by
  rcases s with _ | ⟨v, _ | _⟩
  · simp [shiftForm, evalForm, sval]
  · fin_cases v <;> simp [shiftForm, evalForm, sval]
  · fin_cases v <;> simp [shiftForm, evalForm, sval] <;> ring

/-- The distance by which the direction `d` fails to separate the unshifted pieces. -/
def gap (d : ℤ × ℤ) (A B : Piece) : ℤ :=
  d.1 * (A.ax - B.ax) + d.2 * (A.ay - B.ay) + hi d A.leg - lo d B.leg

/-- The distance by which the direction `d` fails to separate the pieces, as a linear form. -/
def sepForm (d : ℤ × ℤ) (A B : Piece) : LForm :=
  let a := shiftForm d.1 A.sx
  let b := shiftForm d.2 A.sy
  let c := shiftForm (-d.1) B.sx
  let e := shiftForm (-d.2) B.sy
  (gap d A B + a.1 + b.1 + c.1 + e.1, a.2.1 + b.2.1 + c.2.1 + e.2.1, a.2.2.1 + b.2.2.1 + c.2.2.1 + e.2.2.1,
    a.2.2.2 + b.2.2.2 + c.2.2.2 + e.2.2.2)

/-- The largest value of a linear form. -/
def formMax (f : LForm) : ℤ := f.1 + (max 0 (7 * f.2.1) + max 0 (7 * f.2.2.1) + max 0 (7 * f.2.2.2))

/-- The pieces are disjoint for all values that satisfy the side conditions. -/
def sepOk (side : List LForm) (A B : Piece) : Bool :=
  D8.any fun d => decide (formMax (sepForm d A B) ≤ 0) || decide (sepForm d A B ∈ side)

theorem mul_le_max {k : ℤ} {t : ℝ} (h : 0 ≤ t ∧ t ≤ 7) : (k : ℝ) * t ≤ ((max 0 (7 * k) : ℤ) : ℝ) := by
  push_cast
  rcases le_total (k : ℝ) 0 with hk | hk
  · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg hk h.1)
  · exact le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_left h.2 hk])

theorem evalForm_le {f : LForm} {t : Fin 3 → ℝ} (ht : ∀ v, 0 ≤ t v ∧ t v ≤ 7) : evalForm f t ≤ formMax f := by
  have h1 := mul_le_max (k := f.2.1) (ht 0)
  have h2 := mul_le_max (k := f.2.2.1) (ht 1)
  have h3 := mul_le_max (k := f.2.2.2) (ht 2)
  unfold evalForm formMax
  push_cast at h1 h2 h3 ⊢
  linarith

theorem eval_sepForm (d : ℤ × ℤ) (A B : Piece) (t : Fin 3 → ℝ) : evalForm (sepForm d A B) t =
    gap d A B + d.1 * (A.shiftAt t).1 + d.2 * (A.shiftAt t).2 - d.1 * (B.shiftAt t).1 - d.2 * (B.shiftAt t).2 := by
  have h1 := eval_shiftForm d.1 A.sx t
  have h2 := eval_shiftForm d.2 A.sy t
  have h3 := eval_shiftForm (-d.1) B.sx t
  have h4 := eval_shiftForm (-d.2) B.sy t
  simp only [evalForm, sepForm, shiftAt] at *
  push_cast at *
  linarith

theorem sepDir_iff {d : ℤ × ℤ} {A B : Piece} {o : ℤ × ℤ} {u w : Plane} :
    SepDir d (o.1 + A.ax + u.1) (o.2 + A.ay + u.2) A.leg (o.1 + B.ax + w.1) (o.2 + B.ay + w.2) B.leg ↔
      gap d A B + d.1 * u.1 + d.2 * u.2 - d.1 * w.1 - d.2 * w.2 ≤ (0 : ℝ) := by
  unfold SepDir gap
  push_cast
  constructor <;> intro h <;> linarith

/-- The first test is correct. -/
theorem sepOk.separated {side : List LForm} {A B : Piece} (h : sepOk side A B = true) {t : Fin 3 → ℝ}
    (ht : ∀ v, 0 ≤ t v ∧ t v ≤ 7) (hs : ∀ f ∈ side, evalForm f t ≤ 0) (o : ℤ × ℤ) :
    Separated (A.corners o (A.shiftAt t)) (B.corners o (B.shiftAt t)) := by
  simp only [sepOk, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, h⟩ := h
  refine SepDir.separated hd (sepDir_iff.2 ?_)
  rw [← eval_sepForm]
  rcases h with h | h
  · exact (evalForm_le ht).trans (by exact_mod_cast h)
  · exact hs _ h

/-! ### Arbitrary shifts -/

/-- The smallest value for arbitrary shifts. -/
def boxMin (e : ℤ × ℤ) (A B : Piece) : ℤ :=
  gap e A B + (min 0 (e.1 * ran A.sx) + min 0 (e.2 * ran A.sy) + min 0 (-e.1 * ran B.sx) + min 0 (-e.2 * ran B.sy))

/-- The largest difference of the values in two directions, for arbitrary shifts. -/
def diffMax (d e : ℤ × ℤ) (A B : Piece) : ℤ :=
  gap d A B - gap e A B + (max 0 ((d.1 - e.1) * ran A.sx) + max 0 ((d.2 - e.2) * ran A.sy) +
    max 0 ((e.1 - d.1) * ran B.sx) + max 0 ((e.2 - d.2) * ran B.sy))

/-- If the pieces are disjoint, then the direction `d` separates them. -/
def contactOk (d : ℤ × ℤ) (A B : Piece) : Bool :=
  decide (Legs A.leg) && (decide (Legs B.leg) &&
    D8.all fun e => decide (0 < boxMin e A B) || decide (diffMax d e A B ≤ 0))

theorem min_le_mul {k r : ℤ} {t : ℝ} (h : 0 ≤ t ∧ t ≤ r) : ((min 0 (k * r) : ℤ) : ℝ) ≤ k * t := by
  push_cast
  rcases le_total (k : ℝ) 0 with hk | hk
  · exact min_le_of_right_le (by nlinarith)
  · exact min_le_of_left_le (by nlinarith)

theorem mul_le_max' {k r : ℤ} {t : ℝ} (h : 0 ≤ t ∧ t ≤ r) : (k : ℝ) * t ≤ ((max 0 (k * r) : ℤ) : ℝ) := by
  push_cast
  rcases le_total (k : ℝ) 0 with hk | hk
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

/-- The second test is correct. -/
theorem contactOk.le {d : ℤ × ℤ} {A B : Piece} (h : contactOk d A B = true) {o : ℤ × ℤ} {u w : Plane}
    (hu : A.Allowed u) (hw : B.Allowed w) (hd : A.Apart o u B o w) :
    gap d A B + d.1 * u.1 + d.2 * u.2 - d.1 * w.1 - d.2 * w.2 ≤ (0 : ℝ) := by
  simp only [contactOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hA, hB, h⟩ := h
  obtain ⟨e, he, hs⟩ := exists_sepDir hA hB hd
  rw [sepDir_iff] at hs
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hu
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hw
  rcases h e he with h | h
  · exfalso
    have h' : (0 : ℝ) < boxMin e A B := by exact_mod_cast h
    have c1 := min_le_mul (k := e.1) (r := ran A.sx) ⟨a1, by exact_mod_cast a2⟩
    have c2 := min_le_mul (k := e.2) (r := ran A.sy) ⟨a3, by exact_mod_cast a4⟩
    have c3 := min_le_mul (k := -e.1) (r := ran B.sx) ⟨b1, by exact_mod_cast b2⟩
    have c4 := min_le_mul (k := -e.2) (r := ran B.sy) ⟨b3, by exact_mod_cast b4⟩
    rw [boxMin] at h'
    push_cast at h' c1 c2 c3 c4
    linarith
  · have h' : (diffMax d e A B : ℝ) ≤ 0 := by exact_mod_cast h
    have c1 := mul_le_max' (k := d.1 - e.1) (r := ran A.sx) ⟨a1, by exact_mod_cast a2⟩
    have c2 := mul_le_max' (k := d.2 - e.2) (r := ran A.sy) ⟨a3, by exact_mod_cast a4⟩
    have c3 := mul_le_max' (k := e.1 - d.1) (r := ran B.sx) ⟨b1, by exact_mod_cast b2⟩
    have c4 := mul_le_max' (k := e.2 - d.2) (r := ran B.sy) ⟨b3, by exact_mod_cast b4⟩
    rw [diffMax] at h'
    push_cast at h' c1 c2 c3 c4
    linarith

end Piece

end Doors.Real
