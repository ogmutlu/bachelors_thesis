import Doors.Real.TileTable

/-!
# What the tiles transmit

If the pieces of a tile are disjoint, then the pushes that leave the tile are at least as large as the
pushes that enter it.
-/

namespace Doors.Real

namespace Lane

/-- The step to the next tile. -/
def dir : Lane → ℤ × ℤ
  | .R => (1, 0) | .L => (-1, 0) | .U => (0, 1) | .D => (0, -1)

/-- The first triangle of a lane in a tile: right angle and catheti. -/
def entry : Lane → ℤ × ℤ × ℤ × ℤ
  | .R => (0, 72, 8, 8) | .L => (121, 56, -8, -8) | .U => (72, 0, 8, 8) | .D => (56, 121, -8, -8)

/-- The last triangle of a lane in a tile: right angle and catheti. -/
def exit : Lane → ℤ × ℤ × ℤ × ℤ
  | .R => (120, 72, 8, 8) | .L => (1, 56, -8, -8) | .U => (72, 120, 8, 8) | .D => (56, 1, -8, -8)

/-- How far a triangle is pushed along the lane. -/
def push : Lane → Plane → ℝ
  | .R, u => u.1 | .L, u => 7 - u.1 | .U, u => u.2 | .D, u => 7 - u.2

end Lane

/-- The numbers of a piece. -/
def Piece.key (A : Piece) : ℤ × ℤ × ℤ × ℤ := (A.ax, A.ay, A.lx, A.ly)

/-- The index of the first triangle of a lane. -/
def inIdx (k : Kind) (l : Lane) : ℕ := (pieces k).findIdx fun A => decide (A.key = l.entry)

/-- The index of the last triangle of a lane. -/
def outIdx (k : Kind) (l : Lane) : ℕ := (pieces k).findIdx fun A => decide (A.key = l.exit)

/-- The lane enters the tile. -/
def Enters (k : Kind) (l : Lane) : Prop := inIdx k l < (pieces k).length

/-- The lane leaves the tile. -/
def Leaves (k : Kind) (l : Lane) : Prop := outIdx k l < (pieces k).length

instance (k : Kind) (l : Lane) : Decidable (Enters k l) := inferInstanceAs (Decidable (_ < _))
instance (k : Kind) (l : Lane) : Decidable (Leaves k l) := inferInstanceAs (Decidable (_ < _))

/-- The shifts `w` are allowed and make the pieces of a tile disjoint. -/
def Fits (k : Kind) (o : ℤ × ℤ) (w : ℕ → Plane) : Prop :=
  (∀ i < (pieces k).length, (pieceAt k i).Allowed (w i)) ∧
    ∀ i < (pieces k).length, ∀ j < (pieces k).length, i ≠ j →
      (pieceAt k i).Apart o (w i) (pieceAt k j) o (w j)

/-- The push that enters. -/
def inPush (k : Kind) (w : ℕ → Plane) (l : Lane) : ℝ := l.push (w (inIdx k l))

/-- The push that leaves. -/
def outPush (k : Kind) (w : ℕ → Plane) (l : Lane) : ℝ := l.push (w (outIdx k l))

/-- The contacts with their distances. -/
def gapLinks (k : Kind) : List (ℤ × ℕ × ℕ × (ℤ × ℤ)) :=
  (links k).map fun c => (Piece.gap c.2.2 (pieceAt k c.1) (pieceAt k c.2.1), c)

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

theorem Fits.gapLinks_le {k : Kind} {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits k o w) : ∀ c ∈ gapLinks k,
    c.1 + c.2.2.2.1 * (w c.2.1).1 + c.2.2.2.2 * (w c.2.1).2 -
      c.2.2.2.1 * (w c.2.2.1).1 - c.2.2.2.2 * (w c.2.2.1).2 ≤ (0 : ℝ) := by
  intro c hc
  obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
  obtain ⟨h1, h2, h3, h4⟩ := contactOk_links k c hc'
  exact Piece.contactOk.le h4 (h.1 _ h2) (h.1 _ h3) (h.2 _ h2 _ h3 h1)

theorem Fits.zero_x {k : Kind} {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits k o w) {i : ℕ} (hi : i < (pieces k).length)
    (hs : (pieceAt k i).sx = none) : (w i).1 = 0 := by
  have := (h.1 i hi).1
  rw [hs] at this
  exact le_antisymm (by simpa [ran] using this.2) this.1

theorem Fits.zero_y {k : Kind} {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits k o w) {i : ℕ} (hi : i < (pieces k).length)
    (hs : (pieceAt k i).sy = none) : (w i).2 = 0 := by
  have := (h.1 i hi).2
  rw [hs] at this
  exact le_antisymm (by simpa [ran] using this.2) this.1

/-- The first of the two triangles next to the turning triangle: its index and direction. -/
def armP (ge : Bool) : ℕ × Lane := if ge then (5, .D) else (9, .L)

/-- The second of the two triangles next to the turning triangle: its index and direction. -/
def armQ (ge : Bool) : ℕ × Lane := if ge then (7, .L) else (14, .D)

/-- What a tile transmits, for the entering pushes `i` and the leaving pushes `o`. -/
def Fact (w : ℕ → Plane) (i o : Lane → ℝ) : Kind → Prop
  | .empty => True
  | .straight l => i l ≤ o l
  | .belt => i .R ≤ o .R ∧ i .L ≤ o .L
  | .port true neg => i .R ≤ o .R ∧ i .L ≤ o .L ∧ (if neg = true then 7 - o .R ≤ o .U else i .R ≤ o .U)
  | .port false neg => i .R ≤ o .R ∧ i .L ≤ o .L ∧ (if neg = true then 7 - o .L ≤ o .D else i .L ≤ o .D)
  | .leftCap one => i .L ≤ o .R ∧ (one = true → i .L ≤ 1 ∧ 1 ≤ o .R)
  | .rightCap => i .R ≤ o .L
  | .turn up right => i (if up = true then .U else .D) ≤ o (if right = true then .R else .L)
  | .sum up ge => i .R + i (if up = true then .U else .D) + i .L ≤ if ge = true then 15 else 6
  | .inv ge => i .R ≤ (armP ge).2.push (w (armP ge).1) ∧ i .L ≤ (armQ ge).2.push (w (armQ ge).1)

theorem fact_RR {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.straight .R) o w) :
    Fact w (inPush (.straight .R) w) (outPush (.straight .R) w) (.straight .R) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.straight .R) =
    [(0, 0, 2, (1, 0)), (0, 2, 3, (1, 0)), (0, 3, 4, (1, 0)), (0, 4, 1, (1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.straight .R) .R = 0 from by decide +kernel,
    show outIdx (.straight .R) .R = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_LL {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.straight .L) o w) :
    Fact w (inPush (.straight .L) w) (outPush (.straight .L) w) (.straight .L) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.straight .L) =
    [(0, 0, 2, (-1, 0)), (0, 2, 3, (-1, 0)), (0, 3, 4, (-1, 0)), (0, 4, 1, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.straight .L) .L = 0 from by decide +kernel,
    show outIdx (.straight .L) .L = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_UU {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.straight .U) o w) :
    Fact w (inPush (.straight .U) w) (outPush (.straight .U) w) (.straight .U) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.straight .U) =
    [(0, 0, 2, (0, 1)), (0, 2, 3, (0, 1)), (0, 3, 4, (0, 1)), (0, 4, 1, (0, 1))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.straight .U) .U = 0 from by decide +kernel,
    show outIdx (.straight .U) .U = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_DD {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.straight .D) o w) :
    Fact w (inPush (.straight .D) w) (outPush (.straight .D) w) (.straight .D) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.straight .D) =
    [(0, 0, 2, (0, -1)), (0, 2, 3, (0, -1)), (0, 3, 4, (0, -1)), (0, 4, 1, (0, -1))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.straight .D) .D = 0 from by decide +kernel,
    show outIdx (.straight .D) .D = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_plain {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.belt) o w) :
    Fact w (inPush (.belt) w) (outPush (.belt) w) (.belt) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.belt) =
    [(0, 0, 4, (1, 0)), (0, 4, 5, (1, 0)), (0, 5, 6, (1, 0)), (0, 6, 2, (1, 0)),
      (0, 1, 7, (-1, 0)), (0, 7, 8, (-1, 0)), (0, 8, 9, (-1, 0)), (0, 9, 3, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.belt) .R = 0 from by decide +kernel,
    show inIdx (.belt) .L = 1 from by decide +kernel,
    show outIdx (.belt) .R = 2 from by decide +kernel,
    show outIdx (.belt) .L = 3 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_upP {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.port true false) o w) :
    Fact w (inPush (.port true false) w) (outPush (.port true false) w) (.port true false) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.port true false) =
    [(0, 0, 5, (1, 0)), (0, 5, 6, (1, 0)), (0, 6, 8, (1, 0)), (0, 8, 9, (1, 0)),
      (0, 9, 2, (1, 0)), (0, 6, 7, (1, 1)), (0, 7, 10, (0, 1)), (0, 10, 4, (0, 1)),
      (0, 1, 11, (-1, 0)), (0, 11, 12, (-1, 0)), (0, 12, 13, (-1, 0)), (0, 13, 3, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 6) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_x (i := 7) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.port true false) .R = 0 from by decide +kernel,
    show inIdx (.port true false) .L = 1 from by decide +kernel,
    show outIdx (.port true false) .R = 2 from by decide +kernel,
    show outIdx (.port true false) .L = 3 from by decide +kernel,
    show outIdx (.port true false) .U = 4 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_upM {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.port true true) o w) :
    Fact w (inPush (.port true true) w) (outPush (.port true true) w) (.port true true) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.port true true) =
    [(0, 0, 5, (1, 0)), (0, 5, 6, (1, 0)), (0, 6, 8, (1, 0)), (0, 8, 9, (1, 0)),
      (0, 9, 2, (1, 0)), (7, 6, 7, (-1, 1)), (0, 7, 10, (0, 1)), (0, 10, 4, (0, 1)),
      (0, 1, 11, (-1, 0)), (0, 11, 12, (-1, 0)), (0, 12, 13, (-1, 0)), (0, 13, 3, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 6) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_x (i := 7) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.port true true) .R = 0 from by decide +kernel,
    show inIdx (.port true true) .L = 1 from by decide +kernel,
    show outIdx (.port true true) .R = 2 from by decide +kernel,
    show outIdx (.port true true) .L = 3 from by decide +kernel,
    show outIdx (.port true true) .U = 4 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_dnP {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.port false false) o w) :
    Fact w (inPush (.port false false) w) (outPush (.port false false) w) (.port false false) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.port false false) =
    [(0, 0, 5, (1, 0)), (0, 5, 6, (1, 0)), (0, 6, 7, (1, 0)), (0, 7, 2, (1, 0)),
      (0, 1, 8, (-1, 0)), (0, 8, 9, (-1, 0)), (0, 9, 11, (-1, 0)), (0, 11, 12, (-1, 0)),
      (0, 12, 3, (-1, 0)), (0, 9, 10, (-1, -1)), (0, 10, 13, (0, -1)), (0, 13, 4, (0, -1))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 9) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_x (i := 10) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.port false false) .R = 0 from by decide +kernel,
    show inIdx (.port false false) .L = 1 from by decide +kernel,
    show outIdx (.port false false) .R = 2 from by decide +kernel,
    show outIdx (.port false false) .L = 3 from by decide +kernel,
    show outIdx (.port false false) .D = 4 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_dnM {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.port false true) o w) :
    Fact w (inPush (.port false true) w) (outPush (.port false true) w) (.port false true) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.port false true) =
    [(0, 0, 5, (1, 0)), (0, 5, 6, (1, 0)), (0, 6, 7, (1, 0)), (0, 7, 2, (1, 0)),
      (0, 1, 8, (-1, 0)), (0, 8, 9, (-1, 0)), (0, 9, 11, (-1, 0)), (0, 11, 12, (-1, 0)),
      (0, 12, 3, (-1, 0)), (-7, 9, 10, (1, -1)), (0, 10, 13, (0, -1)), (0, 13, 4, (0, -1))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 9) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_x (i := 10) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.port false true) .R = 0 from by decide +kernel,
    show inIdx (.port false true) .L = 1 from by decide +kernel,
    show outIdx (.port false true) .R = 2 from by decide +kernel,
    show outIdx (.port false true) .L = 3 from by decide +kernel,
    show outIdx (.port false true) .D = 4 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_lcap {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.leftCap false) o w) :
    Fact w (inPush (.leftCap false) w) (outPush (.leftCap false) w) (.leftCap false) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.leftCap false) =
    [(0, 0, 2, (-1, 0)), (0, 2, 3, (-1, 0)), (0, 3, 4, (-1, 0)), (7, 4, 5, (-1, 1)),
      (0, 5, 6, (0, 1)), (0, 6, 7, (1, 1)), (0, 7, 8, (1, 0)), (0, 8, 9, (1, 0)),
      (0, 9, 1, (1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 4) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_x (i := 5) (by decide +kernel) (by decide +kernel)
  have z2 := h.zero_x (i := 6) (by decide +kernel) (by decide +kernel)
  have z3 := h.zero_y (i := 7) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.leftCap false) .L = 0 from by decide +kernel,
    show outIdx (.leftCap false) .R = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_lcap1 {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.leftCap true) o w) :
    Fact w (inPush (.leftCap true) w) (outPush (.leftCap true) w) (.leftCap true) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.leftCap true) =
    [(0, 0, 2, (-1, 0)), (0, 2, 3, (-1, 0)), (0, 3, 4, (-1, 0)), (7, 4, 5, (-1, 1)),
      (-1, 5, 6, (0, 1)), (1, 6, 7, (1, 1)), (0, 7, 8, (1, 0)), (0, 8, 9, (1, 0)),
      (0, 9, 1, (1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 4) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_x (i := 5) (by decide +kernel) (by decide +kernel)
  have z2 := h.zero_x (i := 6) (by decide +kernel) (by decide +kernel)
  have z3 := h.zero_y (i := 6) (by decide +kernel) (by decide +kernel)
  have z4 := h.zero_y (i := 7) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.leftCap true) .L = 0 from by decide +kernel,
    show outIdx (.leftCap true) .R = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_rcap {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.rightCap) o w) :
    Fact w (inPush (.rightCap) w) (outPush (.rightCap) w) (.rightCap) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.rightCap) =
    [(0, 0, 2, (1, 0)), (0, 2, 3, (1, 0)), (0, 3, 4, (1, 0)), (-7, 4, 5, (1, -1)),
      (0, 5, 6, (0, -1)), (0, 6, 7, (-1, -1)), (0, 7, 8, (-1, 0)), (0, 8, 9, (-1, 0)),
      (0, 9, 1, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 4) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_x (i := 5) (by decide +kernel) (by decide +kernel)
  have z2 := h.zero_x (i := 6) (by decide +kernel) (by decide +kernel)
  have z3 := h.zero_y (i := 7) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.rightCap) .R = 0 from by decide +kernel,
    show outIdx (.rightCap) .L = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_UR {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.turn true true) o w) :
    Fact w (inPush (.turn true true) w) (outPush (.turn true true) w) (.turn true true) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.turn true true) =
    [(0, 0, 2, (0, 1)), (0, 2, 3, (0, 1)), (0, 3, 4, (1, 1)), (0, 4, 5, (1, 0)),
      (0, 5, 1, (1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_x (i := 3) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_y (i := 4) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.turn true true) .U = 0 from by decide +kernel,
    show outIdx (.turn true true) .R = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_UL {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.turn true false) o w) :
    Fact w (inPush (.turn true false) w) (outPush (.turn true false) w) (.turn true false) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.turn true false) =
    [(0, 0, 2, (0, 1)), (0, 2, 3, (0, 1)), (-7, 3, 4, (-1, 1)), (0, 4, 5, (-1, 0)),
      (0, 5, 1, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_x (i := 3) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_y (i := 4) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.turn true false) .U = 0 from by decide +kernel,
    show outIdx (.turn true false) .L = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_DR {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.turn false true) o w) :
    Fact w (inPush (.turn false true) w) (outPush (.turn false true) w) (.turn false true) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.turn false true) =
    [(0, 0, 2, (0, -1)), (0, 2, 3, (0, -1)), (7, 3, 4, (1, -1)), (0, 4, 5, (1, 0)),
      (0, 5, 1, (1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_x (i := 3) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_y (i := 4) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.turn false true) .D = 0 from by decide +kernel,
    show outIdx (.turn false true) .R = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_DL {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.turn false false) o w) :
    Fact w (inPush (.turn false false) w) (outPush (.turn false false) w) (.turn false false) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.turn false false) =
    [(0, 0, 2, (0, -1)), (0, 2, 3, (0, -1)), (0, 3, 4, (-1, -1)), (0, 4, 5, (-1, 0)),
      (0, 5, 1, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_x (i := 3) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_y (i := 4) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.turn false false) .D = 0 from by decide +kernel,
    show outIdx (.turn false false) .L = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_sumU6 {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.sum true false) o w) :
    Fact w (inPush (.sum true false) w) (outPush (.sum true false) w) (.sum true false) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.sum true false) =
    [(0, 0, 3, (1, 0)), (0, 3, 4, (1, 0)), (1, 4, 6, (1, 1)), (0, 2, 5, (0, 1)),
      (0, 5, 4, (0, 1)), (0, 1, 6, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 6) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.sum true false) .R = 0 from by decide +kernel,
    show inIdx (.sum true false) .L = 1 from by decide +kernel,
    show inIdx (.sum true false) .U = 2 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_sumU15 {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.sum true true) o w) :
    Fact w (inPush (.sum true true) w) (outPush (.sum true true) w) (.sum true true) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.sum true true) =
    [(0, 0, 3, (1, 0)), (0, 3, 4, (1, 0)), (-8, 4, 6, (1, 1)), (0, 2, 5, (0, 1)),
      (0, 5, 4, (0, 1)), (0, 1, 6, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 6) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.sum true true) .R = 0 from by decide +kernel,
    show inIdx (.sum true true) .L = 1 from by decide +kernel,
    show inIdx (.sum true true) .U = 2 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_sumD6 {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.sum false false) o w) :
    Fact w (inPush (.sum false false) w) (outPush (.sum false false) w) (.sum false false) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.sum false false) =
    [(0, 1, 3, (-1, 0)), (0, 3, 4, (-1, 0)), (8, 4, 6, (-1, -1)), (0, 2, 5, (0, -1)),
      (0, 5, 4, (0, -1)), (0, 0, 6, (1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 6) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.sum false false) .R = 0 from by decide +kernel,
    show inIdx (.sum false false) .L = 1 from by decide +kernel,
    show inIdx (.sum false false) .D = 2 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_sumD15 {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.sum false true) o w) :
    Fact w (inPush (.sum false true) w) (outPush (.sum false true) w) (.sum false true) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.sum false true) =
    [(0, 1, 3, (-1, 0)), (0, 3, 4, (-1, 0)), (-1, 4, 6, (-1, -1)), (0, 2, 5, (0, -1)),
      (0, 5, 4, (0, -1)), (0, 0, 6, (1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 6) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.sum false true) .R = 0 from by decide +kernel,
    show inIdx (.sum false true) .L = 1 from by decide +kernel,
    show inIdx (.sum false true) .D = 2 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_le {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.inv false) o w) :
    Fact w (inPush (.inv false) w) (outPush (.inv false) w) (.inv false) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.inv false) =
    [(0, 0, 2, (1, 0)), (0, 2, 3, (1, 0)), (0, 3, 4, (1, 0)), (-7, 4, 5, (1, -1)),
      (0, 5, 6, (0, -1)), (0, 6, 7, (-1, -1)), (0, 7, 8, (-1, 0)), (0, 8, 9, (-1, 1)),
      (0, 1, 10, (-1, 0)), (0, 10, 11, (-1, 0)), (0, 11, 12, (-1, 0)), (0, 12, 13, (-1, 0)),
      (0, 13, 14, (-1, -1))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 4) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_x (i := 5) (by decide +kernel) (by decide +kernel)
  have z2 := h.zero_x (i := 6) (by decide +kernel) (by decide +kernel)
  have z3 := h.zero_y (i := 7) (by decide +kernel) (by decide +kernel)
  have z4 := h.zero_y (i := 8) (by decide +kernel) (by decide +kernel)
  have z5 := h.zero_y (i := 9) (by decide +kernel) (by decide +kernel)
  have z6 := h.zero_y (i := 13) (by decide +kernel) (by decide +kernel)
  have z7 := h.zero_x (i := 14) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.inv false) .R = 0 from by decide +kernel,
    show inIdx (.inv false) .L = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

theorem fact_ge {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits (.inv true) o w) :
    Fact w (inPush (.inv true) w) (outPush (.inv true) w) (.inv true) := by
  have hl := h.gapLinks_le
  rw [show gapLinks (.inv true) =
    [(0, 0, 2, (1, 0)), (0, 2, 3, (1, 0)), (-7, 3, 4, (1, -1)), (0, 4, 5, (0, -1)),
      (0, 1, 6, (-1, 0)), (0, 6, 7, (-1, 0))] from by decide +kernel] at hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hl
  norm_num at hl
  have z0 := h.zero_y (i := 3) (by decide +kernel) (by decide +kernel)
  have z1 := h.zero_x (i := 4) (by decide +kernel) (by decide +kernel)
  simp only [Fact, inPush, outPush, armP, armQ, ite_true, reduceIte, Bool.false_eq_true, show inIdx (.inv true) .R = 0 from by decide +kernel,
    show inIdx (.inv true) .L = 1 from by decide +kernel, Lane.push]
  first
    | linarith
    | (refine ⟨?_, ?_⟩ <;> first | linarith | (refine ⟨?_, ?_⟩ <;> linarith) | (intro _; refine ⟨?_, ?_⟩ <;> linarith) | (intro hh; exact absurd hh (by decide)))

/-- **What the tiles transmit.** -/
theorem Fits.fact {k : Kind} {o : ℤ × ℤ} {w : ℕ → Plane} (h : Fits k o w) : Fact w (inPush k w) (outPush k w) k := by
  match k, h with
  | .empty, _ => trivial
  | .straight .R, h => exact fact_RR h
  | .straight .L, h => exact fact_LL h
  | .straight .U, h => exact fact_UU h
  | .straight .D, h => exact fact_DD h
  | .belt, h => exact fact_plain h
  | .port true false, h => exact fact_upP h
  | .port true true, h => exact fact_upM h
  | .port false false, h => exact fact_dnP h
  | .port false true, h => exact fact_dnM h
  | .leftCap false, h => exact fact_lcap h
  | .leftCap true, h => exact fact_lcap1 h
  | .rightCap, h => exact fact_rcap h
  | .turn true true, h => exact fact_UR h
  | .turn true false, h => exact fact_UL h
  | .turn false true, h => exact fact_DR h
  | .turn false false, h => exact fact_DL h
  | .sum true false, h => exact fact_sumU6 h
  | .sum true true, h => exact fact_sumU15 h
  | .sum false false, h => exact fact_sumD6 h
  | .sum false true, h => exact fact_sumD15 h
  | .inv false, h => exact fact_le h
  | .inv true, h => exact fact_ge h

end Doors.Real
