import Doors.Real.Assembly

/-!
# The layout

Every vertex of the drawing gets its own row and every occurrence of a variable in a constraint gets
its own column. A `Wire` describes one occurrence, together with the extent of its variable and the
centre of its constraint.
-/

namespace Doors.Real

/-- An occurrence of a variable in a constraint. -/
structure Wire where
  /-- The row of the variable. -/
  a : ℕ
  /-- The row of the constraint. -/
  b : ℕ
  /-- The column. -/
  col : ℕ
  /-- The left end of the variable. -/
  lo : ℕ
  /-- The right end of the variable. -/
  hi : ℕ
  /-- The column of the centre of the constraint. -/
  mid : ℕ
  /-- `0` if the wire arrives from the left, `2` if it arrives from the right, `1` for the middle wire. -/
  pos : ℕ
  /-- The wire transmits `7 - t`. -/
  neg : Bool
  /-- The variable has the fixed value `1`. -/
  one : Bool
  /-- The constraint is a sum. -/
  isSum : Bool
  /-- The constraint is a lower bound. -/
  ge : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The tile in the row of the constraint. -/
def conTile (w : Wire) (c : ℕ) : Kind :=
  if c = w.col then
    if w.pos = 1 then .sum (decide (w.a < w.b)) w.ge else .turn (decide (w.a < w.b)) (decide (w.pos = 0))
  else if c = w.mid then (if w.isSum = true then .empty else .inv w.ge)
  else if w.col < c ∧ c < w.mid then .straight .R
  else if w.mid < c ∧ c < w.col then .straight .L
  else .empty

/-- The tile that a wire needs in a cell. -/
def tileOf (w : Wire) (c r : ℕ) : Kind :=
  if r = w.a then
    if c = w.col then .port (decide (w.a < w.b)) w.neg
    else if c = w.lo then .leftCap w.one
    else if c = w.hi then .rightCap
    else .empty
  else if r = w.b then conTile w c
  else if c = w.col then
    if w.a < r ∧ r < w.b then .straight .U else if w.b < r ∧ r < w.a then .straight .D else .empty
  else .empty

/-- The tile of a cell. -/
def tileAt (W : List Wire) (c r : ℕ) : Kind :=
  match W.find? fun w => decide (tileOf w c r ≠ .empty) with
  | some w => tileOf w c r
  | none => if (W.any fun w => decide (r = w.a ∧ w.lo < c ∧ c < w.hi)) = true then .belt else .empty

/-- The row `r` lies strictly between the ends of the wire. -/
def Wire.Passes (w : Wire) (r : ℕ) : Prop := (w.a < r ∧ r < w.b) ∨ (w.b < r ∧ r < w.a)

/-- The conditions on the wires. -/
structure Good (W : List Wire) : Prop where
  col_inj : ∀ w ∈ W, ∀ w' ∈ W, w.col = w'.col → w = w'
  rows : ∀ w ∈ W, ∀ w' ∈ W, w.a ≠ w'.b
  var : ∀ w ∈ W, ∀ w' ∈ W, w.a = w'.a → w.lo = w'.lo ∧ w.hi = w'.hi ∧ w.one = w'.one
  extent : ∀ w ∈ W, w.lo < w.col ∧ w.col < w.hi
  con : ∀ w ∈ W, ∀ w' ∈ W, w.b = w'.b → w.mid = w'.mid ∧ w.isSum = w'.isSum ∧ w.ge = w'.ge
  pos : ∀ w ∈ W, (w.pos = 0 ∧ w.col < w.mid) ∨ (w.pos = 1 ∧ w.col = w.mid ∧ w.isSum = true) ∨
    (w.pos = 2 ∧ w.mid < w.col)
  pos_inj : ∀ w ∈ W, ∀ w' ∈ W, w.b = w'.b → w.pos = w'.pos → w = w'
  pos_ex : ∀ w ∈ W, ∀ p, (p = 0 ∨ p = 2 ∨ p = 1 ∧ w.isSum = true) → ∃ w' ∈ W, w'.b = w.b ∧ w'.pos = p
  pass_var : ∀ w ∈ W, ∀ w' ∈ W, w.Passes w'.a → w.col < w'.lo ∨ w'.hi < w.col
  pass_con : ∀ w ∈ W, ∀ w' ∈ W, ∀ w'' ∈ W, w.Passes w'.b → w''.b = w'.b → w'.pos = 0 → w''.pos = 2 →
    w.col < w'.col ∨ w''.col < w.col

namespace Good

variable {W : List Wire}

/-- A cell in the row of a constraint between the outer wires. -/
theorem con_range (h : Good W) {w : Wire} (hw : w ∈ W) : ∃ u ∈ W, ∃ u' ∈ W, u.b = w.b ∧ u'.b = w.b ∧
    u.pos = 0 ∧ u'.pos = 2 ∧ u.mid = w.mid ∧ u'.mid = w.mid ∧ u.col < w.mid ∧ w.mid < u'.col ∧
      u.col ≤ w.col ∧ w.col ≤ u'.col := by
  obtain ⟨u, hu, h1, h2⟩ := h.pos_ex w hw 0 (.inl rfl)
  obtain ⟨u', hu', h1', h2'⟩ := h.pos_ex w hw 2 (.inr (.inl rfl))
  have m1 := (h.con u hu w hw h1).1
  have m2 := (h.con u' hu' w hw h1').1
  have p1 := h.pos u hu
  have p2 := h.pos u' hu'
  have p3 := h.pos w hw
  refine ⟨u, hu, u', hu', h1, h1', h2, h2', m1, m2, by omega, by omega, ?_, ?_⟩
  · rcases p3 with p3 | p3 | p3
    · rw [h.pos_inj u hu w hw h1 (by omega)]
    · omega
    · omega
  · rcases p3 with p3 | p3 | p3
    · omega
    · omega
    · rw [h.pos_inj u' hu' w hw h1' (by omega)]

theorem conTile_range (h : Good W) {w : Wire} (hw : w ∈ W) {c : ℕ} (hc : conTile w c ≠ .empty) :
    ∃ u ∈ W, ∃ u' ∈ W, u.b = w.b ∧ u'.b = w.b ∧ u.pos = 0 ∧ u'.pos = 2 ∧ u.col ≤ c ∧ c ≤ u'.col := by
  obtain ⟨u, hu, u', hu', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.con_range hw
  refine ⟨u, hu, u', hu', h1, h2, h3, h4, ?_⟩
  unfold conTile at hc
  split at hc
  · omega
  · split at hc
    · omega
    · split at hc
      · omega
      · split at hc
        · omega
        · simp at hc

/-- **All wires agree** on the tile of a cell. -/
theorem tileOf_unique (h : Good W) {w w' : Wire} (hw : w ∈ W) (hw' : w' ∈ W) {c r : ℕ}
    (h1 : tileOf w c r ≠ .empty) (h2 : tileOf w' c r ≠ .empty) : tileOf w c r = tileOf w' c r := by
  -- the general case is symmetric
  wlog hle : (r = w.a) ∨ (r = w.b ∧ r ≠ w'.a) ∨ (r ≠ w.a ∧ r ≠ w.b ∧ r ≠ w'.a ∧ r ≠ w'.b) generalizing w w'
  · refine (this hw' hw h2 h1 ?_).symm
    have := h.rows w hw w' hw'
    have := h.rows w' hw' w hw
    omega
  by_cases hc : w.col = w'.col
  · rw [h.col_inj w hw w' hw' hc]
  have ext := h.extent w hw
  have ext' := h.extent w' hw'
  rcases hle with hr | ⟨hr, hr'⟩ | ⟨r1, r2, r3, r4⟩
  · -- the row of a variable
    by_cases hr' : r = w'.a
    · obtain ⟨e1, e2, e3⟩ := h.var w hw w' hw' (hr.symm.trans hr')
      simp only [tileOf, hr, ite_true] at h1 h2 ⊢
      rw [← hr, hr'] at h2 ⊢
      simp only [ite_true] at h2 ⊢
      rw [e1, e2, e3] at h1 ⊢
      by_cases c1 : c = w.col
      · have : c ≠ w'.col := by omega
        have : c ≠ w'.lo := by omega
        have : c ≠ w'.hi := by omega
        simp_all
      · by_cases c2 : c = w'.col
        · have : c ≠ w'.lo := by omega
          have : c ≠ w'.hi := by omega
          simp_all
        · simp [c1, c2]
    · have hb := h.rows w hw w' hw'
      exfalso
      have p := h.pass_var w' hw' w hw
      simp only [tileOf, hr, ite_true] at h1
      simp only [tileOf, hr', ite_false, show ¬ r = w'.b by omega] at h2
      split at h2
      · next c1 =>
        have p := p (by unfold Wire.Passes; split at h2 <;> [omega; (split at h2 <;> [omega; simp at h2])])
        split at h1
        · omega
        · split at h1
          · omega
          · split at h1
            · omega
            · simp at h1
      · simp at h2
  · -- the row of a constraint
    have hb := h.rows w' hw' w hw
    have t1 : tileOf w c r = conTile w c := by
      have : r ≠ w.a := by have := h.rows w hw w hw; omega
      rw [tileOf, ite_eq_right this, ite_eq_left hr]
    rw [t1] at h1 ⊢
    by_cases hr2 : r = w'.b
    · have t2 : tileOf w' c r = conTile w' c := by rw [tileOf, ite_eq_right hr', ite_eq_left hr2]
      rw [t2] at h2 ⊢
      obtain ⟨e1, e2, e3⟩ := h.con w hw w' hw' (hr.symm.trans hr2)
      have p := h.pos w hw
      have p' := h.pos w' hw'
      have pi : w.pos ≠ w'.pos := fun e => hc (by rw [h.pos_inj w hw w' hw' (hr.symm.trans hr2) e])
      unfold conTile at h1 h2 ⊢
      by_cases c1 : c = w.col
      · exfalso
        have c2 : c ≠ w'.col := by omega
        simp only [c2, ite_false] at h2
        by_cases c3 : c = w'.mid
        · have : w.isSum = true := by rcases p with p | p | p <;> [(exfalso; omega); exact p.2.2; (exfalso; omega)]
          simp [c3, ← e2, this] at h2
        · simp only [c3, ite_false] at h2
          split at h2
          · omega
          · split at h2
            · omega
            · simp at h2
      · simp only [c1, ite_false] at h1 ⊢
        by_cases c3 : c = w.mid
        · have c4 : c = w'.mid := by omega
          simp only [← c3, ite_true] at h1 ⊢
          have c2 : c ≠ w'.col := by
            intro c2
            have : w'.isSum = true := by rcases p' with p | p | p <;> [(exfalso; omega); exact p.2.2; (exfalso; omega)]
            simp [e2, this] at h1
          simp [c2, ← c4, e2, e3]
        · exfalso
          have c4 : c ≠ w'.mid := by omega
          simp only [c3, c4, ite_false] at h1 h2
          split at h1
          · split at h2
            · omega
            · split at h2
              · omega
              · split at h2
                · omega
                · simp at h2
          · split at h1
            · split at h2
              · omega
              · split at h2
                · omega
                · split at h2
                  · omega
                  · simp at h2
            · simp at h1
    · exfalso
      obtain ⟨u, hu, u', hu', k1, k2, k3, k4, k5, k6⟩ := h.conTile_range hw h1
      simp only [tileOf, hr', hr2, ite_false] at h2
      split at h2
      · have p := h.pass_con w' hw' u hu u' hu' (by
          unfold Wire.Passes; split at h2 <;> [omega; (split at h2 <;> [omega; simp at h2])]) (by omega) k3 k4
        omega
      · simp at h2
  · -- two wires in the same column
    exfalso
    simp only [tileOf, r1, r2, r3, r4, ite_false] at h1 h2
    split at h1
    · split at h2
      · omega
      · simp at h2
    · simp at h1

/-- A cell with a wire. -/
theorem tileAt_eq (h : Good W) {w : Wire} (hw : w ∈ W) {c r : ℕ} (h1 : tileOf w c r ≠ .empty) :
    tileAt W c r = tileOf w c r := by
  unfold tileAt
  have hs : (W.find? fun w => decide (tileOf w c r ≠ .empty)).isSome := by
    rw [List.find?_isSome]; exact ⟨w, hw, by simpa using h1⟩
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 hs
  rw [hw']
  exact h.tileOf_unique (List.mem_of_find?_eq_some hw') hw (by simpa using List.find?_some hw') h1

/-- A cell without a wire. -/
theorem tileAt_eq' {c r : ℕ} (h1 : ∀ w ∈ W, tileOf w c r = .empty) :
    tileAt W c r = if ∃ w ∈ W, r = w.a ∧ w.lo < c ∧ c < w.hi then .belt else .empty := by
  unfold tileAt
  have hs : (W.find? fun w => decide (tileOf w c r ≠ .empty)) = none := by
    rw [List.find?_eq_none]; intro w hw; simp [h1 w hw]
  rw [hs]
  simp

/-! ### The tiles along a wire -/

theorem at_lo (h : Good W) {w : Wire} (hw : w ∈ W) : tileAt W w.lo w.a = .leftCap w.one := by
  have e := h.extent w hw
  have : tileOf w w.lo w.a = .leftCap w.one := by simp [tileOf, show w.lo ≠ w.col by omega]
  rw [h.tileAt_eq hw (by rw [this]; simp), this]

theorem at_hi (h : Good W) {w : Wire} (hw : w ∈ W) : tileAt W w.hi w.a = .rightCap := by
  have e := h.extent w hw
  have : tileOf w w.hi w.a = .rightCap := by
    simp [tileOf, show w.hi ≠ w.col by omega, show w.hi ≠ w.lo by omega]
  rw [h.tileAt_eq hw (by rw [this]; simp), this]

theorem at_port (h : Good W) {w : Wire} (hw : w ∈ W) :
    tileAt W w.col w.a = .port (decide (w.a < w.b)) w.neg := by
  have : tileOf w w.col w.a = .port (decide (w.a < w.b)) w.neg := by simp [tileOf]
  rw [h.tileAt_eq hw (by rw [this]; simp), this]

/-- Between the ends of a variable. -/
theorem at_var (h : Good W) {w : Wire} (hw : w ∈ W) {c : ℕ} (h1 : w.lo < c) (h2 : c < w.hi) :
    tileAt W c w.a = .belt ∨ ∃ up neg, tileAt W c w.a = .port up neg := by
  by_cases hc : ∃ w' ∈ W, tileOf w' c w.a ≠ .empty
  · obtain ⟨w', hw', hc⟩ := hc
    rw [h.tileAt_eq hw' hc]
    right
    by_cases hr : w.a = w'.a
    · obtain ⟨e1, e2, e3⟩ := h.var w hw w' hw' hr
      unfold tileOf at hc ⊢
      rw [ite_eq_left hr] at hc ⊢
      split at hc
      · next hcc => rw [ite_eq_left hcc]; exact ⟨_, _, rfl⟩
      · split at hc
        · omega
        · split at hc
          · omega
          · simp at hc
    · exfalso
      have hb := h.rows w hw w' hw'
      have p := h.pass_var w' hw' w hw
      simp only [tileOf, hr, hb, ite_false] at hc
      split at hc
      · have p := p (by unfold Wire.Passes; split at hc <;> [omega; (split at hc <;> [omega; simp at hc])])
        omega
      · simp at hc
  · push Not at hc
    left
    rw [tileAt_eq' hc, ite_eq_left ⟨w, hw, rfl, h1, h2⟩]

theorem at_pass_up (h : Good W) {w : Wire} (hw : w ∈ W) {r : ℕ} (h1 : w.a < r) (h2 : r < w.b) :
    tileAt W w.col r = .straight .U := by
  have : tileOf w w.col r = .straight .U := by
    simp [tileOf, h1, h2, show r ≠ w.a by omega, show r ≠ w.b by omega]
  rw [h.tileAt_eq hw (by rw [this]; simp), this]

theorem at_pass_down (h : Good W) {w : Wire} (hw : w ∈ W) {r : ℕ} (h1 : w.b < r) (h2 : r < w.a) :
    tileAt W w.col r = .straight .D := by
  have : tileOf w w.col r = .straight .D := by
    simp [tileOf, h1, h2, show r ≠ w.a by omega, show r ≠ w.b by omega, show ¬ w.a < r by omega]
  rw [h.tileAt_eq hw (by rw [this]; simp), this]

theorem at_con (h : Good W) {w : Wire} (hw : w ∈ W) {c : ℕ} (h1 : conTile w c ≠ .empty) :
    tileAt W c w.b = conTile w c := by
  have : tileOf w c w.b = conTile w c := by
    have := h.rows w hw w hw
    rw [tileOf, ite_eq_right this.symm, ite_eq_left rfl]
  rw [h.tileAt_eq hw (by rw [this]; exact h1), this]

theorem at_first (h : Good W) {w : Wire} (hw : w ∈ W) (hp : w.pos = 0) :
    tileAt W w.col w.b = .turn (decide (w.a < w.b)) true := by
  have : conTile w w.col = .turn (decide (w.a < w.b)) true := by simp [conTile, hp]
  rw [h.at_con hw (by rw [this]; simp), this]

theorem at_last (h : Good W) {w : Wire} (hw : w ∈ W) (hp : w.pos = 2) :
    tileAt W w.col w.b = .turn (decide (w.a < w.b)) false := by
  have : conTile w w.col = .turn (decide (w.a < w.b)) false := by simp [conTile, hp]
  rw [h.at_con hw (by rw [this]; simp), this]

theorem at_sum (h : Good W) {w : Wire} (hw : w ∈ W) (hp : w.pos = 1) :
    tileAt W w.col w.b = .sum (decide (w.a < w.b)) w.ge := by
  have : conTile w w.col = .sum (decide (w.a < w.b)) w.ge := by simp [conTile, hp]
  rw [h.at_con hw (by rw [this]; simp), this]

theorem at_inv (h : Good W) {w : Wire} (hw : w ∈ W) (hs : w.isSum = false) :
    tileAt W w.mid w.b = .inv w.ge := by
  have p := h.pos w hw
  have : conTile w w.mid = .inv w.ge := by
    have : w.mid ≠ w.col := by
      rcases p with p | p | p
      · omega
      · rw [hs] at p; simp at p
      · omega
    simp [conTile, this, hs]
  rw [h.at_con hw (by rw [this]; simp), this]

theorem at_right (h : Good W) {w : Wire} (hw : w ∈ W) {c : ℕ} (h1 : w.col < c) (h2 : c < w.mid) :
    tileAt W c w.b = .straight .R := by
  have : conTile w c = .straight .R := by
    simp [conTile, h1, h2, show c ≠ w.col by omega, show c ≠ w.mid by omega]
  rw [h.at_con hw (by rw [this]; simp), this]

theorem at_left (h : Good W) {w : Wire} (hw : w ∈ W) {c : ℕ} (h1 : w.mid < c) (h2 : c < w.col) :
    tileAt W c w.b = .straight .L := by
  have : conTile w c = .straight .L := by
    simp [conTile, h1, h2, show c ≠ w.col by omega, show c ≠ w.mid by omega, show ¬ w.col < c by omega]
  rw [h.at_con hw (by rw [this]; simp), this]

end Good

end Doors.Real
