import Doors.Real.Layout

/-!
# From a placement to a solution

Following the pushes along the wires, every solution of the instance gives values of the variables that
satisfy the constraints.
-/

namespace Doors.Real

/-- The lanes that enter a tile. -/
def entersB : Kind → Lane → Bool
  | .straight l, l' => decide (l = l')
  | .belt, l => decide (l = .R ∨ l = .L)
  | .port _ _, l => decide (l = .R ∨ l = .L)
  | .leftCap _, l => decide (l = .L)
  | .rightCap, l => decide (l = .R)
  | .turn up _, l => decide (l = if up = true then .U else .D)
  | .sum up _, l => decide (l = .R ∨ l = .L ∨ l = if up = true then .U else .D)
  | .inv _, l => decide (l = .R ∨ l = .L)
  | .empty, _ => false

/-- The lanes that leave a tile. -/
def leavesB : Kind → Lane → Bool
  | .straight l, l' => decide (l = l')
  | .belt, l => decide (l = .R ∨ l = .L)
  | .port up _, l => decide (l = .R ∨ l = .L ∨ l = if up = true then .U else .D)
  | .leftCap _, l => decide (l = .R)
  | .rightCap, l => decide (l = .L)
  | .turn _ right, l => decide (l = if right = true then .R else .L)
  | _, _ => false

theorem enters_iff : ∀ k l, Enters k l ↔ entersB k l = true := by decide +kernel

theorem leaves_iff : ∀ k l, Leaves k l ↔ leavesB k l = true := by decide +kernel

/-- The tile of a cell with integer coordinates. -/
def gridKind (W : List Wire) (z : Cell) : Kind := tileAt W z.1.toNat z.2.toNat

/-- The cells. -/
def grid (C R : ℕ) : List Cell := (List.range C).flatMap fun c : ℕ => (List.range R).map fun r : ℕ => ((c : ℤ), (r : ℤ))

/-- The instance for a list of wires. -/
def layoutInstance (W : List Wire) (C R : ℕ) : Instance := assemble (grid C R) (gridKind W)

theorem mem_grid {C R : ℕ} {z : Cell} : z ∈ grid C R ↔ ∃ c < C, ∃ r < R, z = ((c : ℤ), (r : ℤ)) := by
  simp only [grid, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, hc, r, hr, rfl⟩; exact ⟨c, hc, r, hr, rfl⟩
  · rintro ⟨c, hc, r, hr, rfl⟩; exact ⟨c, hc, r, hr, rfl⟩

theorem grid_nodup (C R : ℕ) : (grid C R).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun c _ => List.nodup_range.map fun i j e => by simpa using (Prod.ext_iff.1 e).2, ?_⟩
  refine List.nodup_range.imp fun {a b} hab => List.disjoint_left.2 fun x hx hy => hab ?_
  simp only [List.mem_map] at hx hy
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, h⟩ := hy
  simpa using (Prod.ext_iff.1 h).1.symm

/-- The value that a wire transmits. -/
def sv (t : ℕ → ℝ) (w : Wire) : ℝ := if w.neg = true then 7 - t w.a else t w.a

/-- The values satisfy all constraints. -/
structure Sat (W : List Wire) (t : ℕ → ℝ) : Prop where
  range : ∀ r, 0 ≤ t r ∧ t r ≤ 7
  one : ∀ w ∈ W, w.one = true → t w.a = 1
  sum : ∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W, v.b = u.b → w.b = u.b → u.pos = 0 → v.pos = 1 → w.pos = 2 → u.isSum = true →
    sv t u + sv t v + sv t w ≤ if u.ge = true then 15 else 6
  prod : ∀ u ∈ W, ∀ w ∈ W, w.b = u.b → u.pos = 0 → w.pos = 2 → u.isSum = false → Product u.ge (sv t u) (sv t w)

/-- All wires lie in the grid. -/
def Bounded (W : List Wire) (C R : ℕ) : Prop := ∀ w ∈ W, w.a < R ∧ w.b < R ∧ w.hi < C

theorem push_mem {k : Kind} {i : ℕ} (hi : i < (pieces k).length) {l : Lane}
    (h : (pieceAt k i).key = l.exit ∨ (pieceAt k i).key = l.entry) {u : Plane} (hu : (pieceAt k i).Allowed u) :
    0 ≤ l.push u ∧ l.push u ≤ 7 := by
  have := along_of_allowed hi h hu
  cases l <;> simp [Lane.Along, Lane.dir] at this <;> simp [Lane.push] <;> constructor <;> linarith

theorem Product.mono {ge : Bool} {p q p' q' : ℝ} (h : Product ge p' q') (h1 : p ≤ p') (h2 : q ≤ q') (h3 : 0 ≤ p)
    (h4 : 0 ≤ q) (h5 : p' ≤ 7) (h6 : q' ≤ 7) : Product ge p q := by
  cases ge
  · simp only [Product, Bool.false_eq_true, ite_false] at h ⊢
    exact (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)).trans h
  · simp only [Product, ite_true] at h ⊢
    exact h.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

/-- **A placement gives a solution.** -/
theorem exists_sat {W : List Wire} (hG : Good W) {C R : ℕ} (hB : Bounded W C R)
    (h : layoutInstance W C R ∈ RealTriangularDoorPlacement) : ∃ t, Sat W t := by
  obtain ⟨s, hF, hP, hT⟩ := exists_fits (grid_nodup C R) h
  -- the pushes that enter and leave the cells
  set i : ℕ → ℕ → Lane → ℝ := fun c r l => inPush (tileAt W c r) (s (c, r)) l with hi
  set o : ℕ → ℕ → Lane → ℝ := fun c r l => outPush (tileAt W c r) (s (c, r)) l with ho
  have fits (c r : ℕ) (hc : c < C) (hr : r < R) : Fits (tileAt W c r) (corner (c, r)) (s (c, r)) := by
    simpa [gridKind] using hF _ (mem_grid.2 ⟨c, hc, r, hr, rfl⟩)
  have fact (c r : ℕ) (hc : c < C) (hr : r < R) : Fact (s (c, r)) (i c r) (o c r) (tileAt W c r) :=
    (fits c r hc hr).fact
  have ri (c r : ℕ) (hc : c < C) (hr : r < R) (l : Lane) (he : entersB (tileAt W c r) l = true) :
      0 ≤ i c r l ∧ i c r l ≤ 7 := by
    have he := (enters_iff _ _).2 he
    exact push_mem he (.inr ((key_idx _ l).2 he)) ((fits c r hc hr).1 _ he)
  have ro (c r : ℕ) (hc : c < C) (hr : r < R) (l : Lane) (he : leavesB (tileAt W c r) l = true) :
      0 ≤ o c r l ∧ o c r l ≤ 7 := by
    have he := (leaves_iff _ _).2 he
    exact push_mem he (.inl ((key_idx _ l).1 he)) ((fits c r hc hr).1 _ he)
  have step (l : Lane) (c r c' r' : ℕ) (hc : c < C) (hr : r < R) (hc' : c' < C) (hr' : r' < R)
      (e : ((c' : ℤ), (r' : ℤ)) = ((c : ℤ), (r : ℤ)) + l.dir) (h1 : leavesB (tileAt W c r) l = true)
      (h2 : entersB (tileAt W c' r') l = true) : o c r l ≤ i c' r' l := by
    have := hT _ (mem_grid.2 ⟨c, hc, r, hr, rfl⟩) l (by rw [← e]; exact mem_grid.2 ⟨c', hc', r', hr', rfl⟩)
      (by simpa [gridKind] using (leaves_iff _ _).2 h1) (by rw [← e]; simpa [gridKind] using (enters_iff _ _).2 h2)
    rw [← e] at this
    simpa [gridKind] using this
  -- the row of a variable
  have belt (w : Wire) (hw : w ∈ W) (c : ℕ) (h1 : w.lo < c) (h2 : c < w.hi) : (∀ l, l = .R ∨ l = .L →
      entersB (tileAt W c w.a) l = true ∧ leavesB (tileAt W c w.a) l = true) ∧
      i c w.a .R ≤ o c w.a .R ∧ i c w.a .L ≤ o c w.a .L := by
    have f := fact c w.a (h2.trans (hB w hw).2.2) (hB w hw).1
    rcases hG.at_var hw h1 h2 with e | ⟨up, neg, e⟩ <;> rw [e] at f ⊢
    · exact ⟨by rintro l (rfl | rfl) <;> simp [entersB, leavesB], f⟩
    · refine ⟨by rintro l (rfl | rfl) <;> simp [entersB, leavesB], ?_⟩
      cases up <;> exact ⟨f.1, f.2.1⟩
  have eR (w : Wire) (hw : w ∈ W) (c : ℕ) (h1 : w.lo < c) (h2 : c ≤ w.hi) : entersB (tileAt W c w.a) .R = true := by
    rcases h2.lt_or_eq with h2 | rfl
    · exact ((belt w hw c h1 h2).1 _ (.inl rfl)).1
    · rw [hG.at_hi hw]; rfl
  have lR (w : Wire) (hw : w ∈ W) (c : ℕ) (h1 : w.lo ≤ c) (h2 : c < w.hi) : leavesB (tileAt W c w.a) .R = true := by
    rcases h1.lt_or_eq with h1 | rfl
    · exact ((belt w hw c h1 h2).1 _ (.inl rfl)).2
    · rw [hG.at_lo hw]; rfl
  have eL (w : Wire) (hw : w ∈ W) (c : ℕ) (h1 : w.lo ≤ c) (h2 : c < w.hi) : entersB (tileAt W c w.a) .L = true := by
    rcases h1.lt_or_eq with h1 | rfl
    · exact ((belt w hw c h1 h2).1 _ (.inr rfl)).1
    · rw [hG.at_lo hw]; rfl
  have lL (w : Wire) (hw : w ∈ W) (c : ℕ) (h1 : w.lo < c) (h2 : c ≤ w.hi) : leavesB (tileAt W c w.a) .L = true := by
    rcases h2.lt_or_eq with h2 | rfl
    · exact ((belt w hw c h1 h2).1 _ (.inr rfl)).2
    · rw [hG.at_hi hw]; rfl
  have chainR (w : Wire) (hw : w ∈ W) (c : ℕ) (h1 : w.lo ≤ c) (c' : ℕ) (h2 : c + 1 ≤ c') :
      c' ≤ w.hi → o c w.a .R ≤ i c' w.a .R := by
    obtain ⟨b1, b2, b3⟩ := hB w hw
    induction c', h2 using Nat.le_induction with
    | base =>
      intro h3
      exact step .R c w.a (c + 1) w.a (by omega) b1 (by omega) b1 (by simp [Lane.dir])
        (lR w hw c h1 (by omega)) (eR w hw _ (by omega) h3)
    | succ c' h2 ih =>
      intro h3
      refine (ih (by omega)).trans (((belt w hw c' (by omega) (by omega)).2.1).trans ?_)
      exact step .R c' w.a (c' + 1) w.a (by omega) b1 (by omega) b1 (by simp [Lane.dir])
        (lR w hw c' (by omega) (by omega)) (eR w hw _ (by omega) h3)
  have chainL (w : Wire) (hw : w ∈ W) (c : ℕ) (h1 : c ≤ w.hi) (n : ℕ) :
      ∀ c', c' + 1 + n = c → w.lo ≤ c' → o c w.a .L ≤ i c' w.a .L := by
    obtain ⟨b1, b2, b3⟩ := hB w hw
    induction n with
    | zero =>
      rintro c' rfl h3
      exact step .L (c' + 1) w.a c' w.a (by omega) b1 (by omega) b1 (by simp [Lane.dir])
        (lL w hw _ (by omega) (by omega)) (eL w hw c' h3 (by omega))
    | succ n ih =>
      intro c' hc h3
      refine (ih (c' + 1) (by omega) (by omega)).trans (((belt w hw (c' + 1) (by omega) (by omega)).2.2).trans ?_)
      exact step .L (c' + 1) w.a c' w.a (by omega) b1 (by omega) b1 (by simp [Lane.dir])
        (lL w hw _ (by omega) (by omega)) (eL w hw c' h3 (by omega))
  -- the value of a variable
  classical
  let t : ℕ → ℝ := fun r => if h : ∃ w ∈ W, w.a = r then o h.choose.lo r .R else 0
  have ht (w : Wire) (hw : w ∈ W) : t w.a = o w.lo w.a .R := by
    have h : ∃ w' ∈ W, w'.a = w.a := ⟨w, hw, rfl⟩
    have e := (hG.var _ h.choose_spec.1 _ hw h.choose_spec.2).1
    simp only [t, dite_eq_left h, e]
  have trange (r : ℕ) : 0 ≤ t r ∧ t r ≤ 7 := by
    by_cases h : ∃ w ∈ W, w.a = r
    · obtain ⟨w, hw, rfl⟩ := h
      have := hG.extent w hw
      obtain ⟨b1, b2, b3⟩ := hB w hw
      rw [ht w hw]
      exact ro _ _ (by omega) b1 _ (lR w hw _ le_rfl (by omega))
    · simp [t, h]
  have cap (w : Wire) (hw : w ∈ W) : i w.lo w.a .L ≤ t w.a ∧ (w.one = true → t w.a = 1) ∧
      i w.hi w.a .R ≤ o w.hi w.a .L ∧ t w.a ≤ i w.hi w.a .R ∧ o w.hi w.a .L ≤ i w.lo w.a .L := by
    have e := hG.extent w hw
    obtain ⟨b1, b2, b3⟩ := hB w hw
    have f := fact w.lo w.a (by omega) b1
    have g := fact w.hi w.a (by omega) b1
    rw [hG.at_lo hw] at f
    rw [hG.at_hi hw] at g
    have k1 := chainR w hw w.lo le_rfl w.hi (by omega) le_rfl
    have k2 := chainL w hw w.hi le_rfl (w.hi - w.lo - 1) w.lo (by omega) le_rfl
    simp only [Fact] at f g
    rw [ht w hw]
    refine ⟨f.1, fun h => ?_, g, k1, k2⟩
    have := f.2 h
    linarith
  -- what a wire transmits
  have srange (w : Wire) : 0 ≤ sv t w ∧ sv t w ≤ 7 := by
    have := trange w.a
    unfold sv
    split <;> constructor <;> linarith
  have port (w : Wire) (hw : w ∈ W) : sv t w ≤ o w.col w.a (if w.a < w.b then .U else .D) := by
    have e := hG.extent w hw
    obtain ⟨b1, b2, b3⟩ := hB w hw
    obtain ⟨c1, -, c2, c3, c4⟩ := cap w hw
    have f := fact w.col w.a (by omega) b1
    have k1 := chainR w hw w.lo le_rfl w.col (by omega) (by omega)
    have k2 := chainR w hw w.col (by omega) w.hi (by omega) le_rfl
    have k3 := chainL w hw w.hi le_rfl (w.hi - w.col - 1) w.col (by omega) (by omega)
    have k4 := chainL w hw w.col (by omega) (w.col - w.lo - 1) w.lo (by omega) le_rfl
    rw [← ht w hw] at k1
    rw [hG.at_port hw] at f
    unfold sv
    by_cases hab : w.a < w.b
    · simp only [hab, decide_true, Fact, ite_true] at f ⊢
      obtain ⟨f1, f2, f3⟩ := f
      split at f3
      · next hn => rw [ite_eq_left hn]; linarith
      · next hn => rw [ite_eq_right hn]; linarith
    · simp only [hab, decide_false, Fact, ite_false] at f ⊢
      obtain ⟨f1, f2, f3⟩ := f
      split at f3
      · next hn => rw [ite_eq_left hn]; linarith
      · next hn => rw [ite_eq_right hn]; linarith
  have colC (w : Wire) (hw : w ∈ W) : w.col < C := by have := hG.extent w hw; have := (hB w hw).2.2; omega
  have up (w : Wire) (hw : w ∈ W) (hab : w.a < w.b) (e1 : entersB (tileAt W w.col w.b) .U = true) (r : ℕ)
      (h1 : w.a + 1 ≤ r) : r ≤ w.b → sv t w ≤ i w.col r .U := by
    obtain ⟨b1, b2, b3⟩ := hB w hw
    have en (r : ℕ) (h1 : w.a < r) (h2 : r ≤ w.b) : entersB (tileAt W w.col r) .U = true := by
      rcases h2.lt_or_eq with h2 | rfl
      · rw [hG.at_pass_up hw h1 h2]; rfl
      · exact e1
    have p := port w hw
    rw [ite_eq_left hab] at p
    induction r, h1 using Nat.le_induction with
    | base =>
      intro h2
      refine p.trans (step .U w.col w.a w.col (w.a + 1) (colC w hw) b1 (colC w hw) (by omega) (by simp [Lane.dir]) ?_
        (en _ (by omega) h2))
      rw [hG.at_port hw]; simp [leavesB, hab]
    | succ r h1 ih =>
      intro h2
      have f := fact w.col r (colC w hw) (by omega)
      rw [hG.at_pass_up hw (by omega) (by omega)] at f
      refine (ih (by omega)).trans (le_trans f ?_)
      refine step .U w.col r w.col (r + 1) (colC w hw) (by omega) (colC w hw) (by omega) (by simp [Lane.dir]) ?_
        (en _ (by omega) h2)
      rw [hG.at_pass_up hw (by omega) (by omega)]; rfl
  have down (w : Wire) (hw : w ∈ W) (hab : w.b < w.a) (e1 : entersB (tileAt W w.col w.b) .D = true) (n : ℕ) :
      ∀ r, r + 1 + n = w.a → w.b ≤ r → sv t w ≤ i w.col r .D := by
    obtain ⟨b1, b2, b3⟩ := hB w hw
    have en (r : ℕ) (h1 : w.b ≤ r) (h2 : r < w.a) : entersB (tileAt W w.col r) .D = true := by
      rcases h1.lt_or_eq with h1 | rfl
      · rw [hG.at_pass_down hw h1 h2]; rfl
      · exact e1
    have p := port w hw
    rw [ite_eq_right (by omega)] at p
    induction n with
    | zero =>
      intro r hr h2
      refine p.trans (step .D w.col w.a w.col r (colC w hw) b1 (colC w hw) (by omega) (by simp [Lane.dir, ← hr]) ?_
        (en _ h2 (by omega)))
      rw [hG.at_port hw]; simp [leavesB, show ¬ w.a < w.b by omega]
    | succ n ih =>
      intro r hr h2
      have f := fact w.col (r + 1) (colC w hw) (by omega)
      rw [hG.at_pass_down hw (by omega) (by omega)] at f
      refine (ih (r + 1) (by omega) (by omega)).trans (le_trans f ?_)
      refine step .D w.col (r + 1) w.col r (colC w hw) (by omega) (colC w hw) (by omega) (by simp [Lane.dir]) ?_
        (en _ h2 (by omega))
      rw [hG.at_pass_down hw (by omega) (by omega)]; rfl
  -- the wire arrives at its constraint
  have arrive (w : Wire) (hw : w ∈ W) (e1 : entersB (tileAt W w.col w.b) (if w.a < w.b then .U else .D) = true) :
      sv t w ≤ i w.col w.b (if w.a < w.b then .U else .D) := by
    have := hG.rows w hw w hw
    by_cases hab : w.a < w.b
    · rw [ite_eq_left hab] at e1 ⊢
      exact up w hw hab e1 w.b (by omega) le_rfl
    · rw [ite_eq_right hab] at e1 ⊢
      exact down w hw (by omega) e1 (w.a - w.b - 1) w.b (by omega) le_rfl
  have first (w : Wire) (hw : w ∈ W) (hp : w.pos = 0) (e1 : entersB (tileAt W w.mid w.b) .R = true) :
      w.mid < C → sv t w ≤ i w.mid w.b .R := by
    intro hC
    obtain ⟨b1, b2, b3⟩ := hB w hw
    have p := hG.pos w hw
    have a := arrive w hw (by rw [hG.at_first hw hp]; by_cases hab : w.a < w.b <;> simp [entersB, hab])
    have f := fact w.col w.b (colC w hw) b2
    rw [hG.at_first hw hp] at f
    have f : sv t w ≤ o w.col w.b .R := by
      refine a.trans ?_
      by_cases hab : w.a < w.b <;> simpa [Fact, hab] using f
    have en (c : ℕ) (h1 : w.col < c) (h2 : c ≤ w.mid) : entersB (tileAt W c w.b) .R = true := by
      rcases h2.lt_or_eq with h2 | rfl
      · rw [hG.at_right hw h1 h2]; rfl
      · exact e1
    have key (c : ℕ) (h1 : w.col + 1 ≤ c) : c ≤ w.mid → sv t w ≤ i c w.b .R := by
      induction c, h1 using Nat.le_induction with
      | base =>
        intro h2
        refine f.trans (step .R w.col w.b (w.col + 1) w.b (colC w hw) b2 (by omega) b2 (by simp [Lane.dir]) ?_
          (en _ (by omega) h2))
        rw [hG.at_first hw hp]; rfl
      | succ c h1 ih =>
        intro h2
        have f := fact c w.b (by omega) b2
        rw [hG.at_right hw (by omega) (by omega)] at f
        refine (ih (by omega)).trans (le_trans f ?_)
        refine step .R c w.b (c + 1) w.b (by omega) b2 (by omega) b2 (by simp [Lane.dir]) ?_ (en _ (by omega) h2)
        rw [hG.at_right hw (by omega) (by omega)]; rfl
    exact key w.mid (by omega) le_rfl
  have last (w : Wire) (hw : w ∈ W) (hp : w.pos = 2) (e1 : entersB (tileAt W w.mid w.b) .L = true) :
      sv t w ≤ i w.mid w.b .L := by
    obtain ⟨b1, b2, b3⟩ := hB w hw
    have p := hG.pos w hw
    have cC := colC w hw
    have a := arrive w hw (by rw [hG.at_last hw hp]; by_cases hab : w.a < w.b <;> simp [entersB, hab])
    have f := fact w.col w.b (colC w hw) b2
    rw [hG.at_last hw hp] at f
    have f : sv t w ≤ o w.col w.b .L := by
      refine a.trans ?_
      by_cases hab : w.a < w.b <;> simpa [Fact, hab] using f
    have en (c : ℕ) (h1 : w.mid ≤ c) (h2 : c < w.col) : entersB (tileAt W c w.b) .L = true := by
      rcases h1.lt_or_eq with h1 | rfl
      · rw [hG.at_left hw h1 h2]; rfl
      · exact e1
    have key (n : ℕ) : ∀ c, c + 1 + n = w.col → w.mid ≤ c → sv t w ≤ i c w.b .L := by
      induction n with
      | zero =>
        intro c hc h2
        refine f.trans (step .L w.col w.b c w.b (colC w hw) b2 (by omega) b2 (by simp [Lane.dir, ← hc]) ?_
          (en _ h2 (by omega)))
        rw [hG.at_last hw hp]; rfl
      | succ n ih =>
        intro c hc h2
        have f := fact (c + 1) w.b (by omega) b2
        rw [hG.at_left hw (by omega) (by omega)] at f
        refine (ih (c + 1) (by omega) (by omega)).trans (le_trans f ?_)
        refine step .L (c + 1) w.b c w.b (by omega) b2 (by omega) b2 (by simp [Lane.dir]) ?_ (en _ h2 (by omega))
        rw [hG.at_left hw (by omega) (by omega)]; rfl
    exact key (w.col - w.mid - 1) w.mid (by omega) le_rfl
  refine ⟨t, trange, fun w hw => (cap w hw).2.1, ?_, ?_⟩
  · intro u hu v hv w hw e1 e2 p1 p2 p3 hs
    obtain ⟨m1, s1, g1⟩ := hG.con v hv u hu e1
    obtain ⟨m2, s2, g2⟩ := hG.con w hw u hu e2
    have q := hG.pos v hv
    have hk := hG.at_sum hv p2
    have hm : v.col = u.mid := by omega
    have cC := colC v hv
    have k1 := first u hu p1 (by rw [← hm, ← e1, hk]; by_cases hab : v.a < v.b <;> simp [entersB]) (by omega)
    have k2 := arrive v hv (by rw [hk]; by_cases hab : v.a < v.b <;> simp [entersB, hab])
    have k3 := last w hw p3 (by rw [m2, ← hm, e2, ← e1, hk]; by_cases hab : v.a < v.b <;> simp [entersB])
    have f := fact v.col v.b cC (hB v hv).2.1
    rw [hk] at f
    rw [m2, ← hm, e2, ← e1] at k3
    rw [← hm, ← e1] at k1
    rw [g1] at f
    by_cases hab : v.a < v.b
    · simp only [Fact, hab, decide_true, ite_true] at f k2
      linarith
    · simp only [Fact, hab, decide_false, Bool.false_eq_true, ite_false] at f k2
      linarith
  · intro u hu w hw e2 p1 p3 hs
    obtain ⟨m2, s2, g2⟩ := hG.con w hw u hu e2
    have hk := hG.at_inv hu hs
    have q := hG.pos w hw
    have cC := colC w hw
    have b2 := (hB u hu).2.1
    have k1 := first u hu p1 (by rw [hk]; rfl) (by omega)
    have k3 := last w hw p3 (by rw [m2, e2, hk]; rfl)
    rw [m2, e2] at k3
    have r1 := ri u.mid u.b (by omega) b2 .R (by rw [hk]; rfl)
    have r2 := ri u.mid u.b (by omega) b2 .L (by rw [hk]; rfl)
    have pr := hP _ (mem_grid.2 ⟨u.mid, by omega, u.b, b2, rfl⟩) u.ge (by simpa [gridKind] using hk)
    have pr : Product u.ge (i u.mid u.b .R) (i u.mid u.b .L) := by simpa [gridKind] using pr
    exact pr.mono k1 k3 (srange u).1 (srange w).1 r1.2 r2.2

end Doors.Real
