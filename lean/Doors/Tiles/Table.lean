import Doors.Tiles.World

/-!
# The tiles of the reductions

All doors have length 2 and a tile has side 12. A tile has up to three ports and one of two kinds:

* `nand`: not all ports may open into the tile. With two ports this is a piece of the transport gadget
  (Figure 3.5) or a bend, with three ports it is the clause gadget (Figure 3.7) with transports.
  With one port, the port has to open outwards. Without ports the tile has no legal state.
* `split`: the ports are divided into two classes, and ports of different classes may not both open
  into the tile. With three ports this is a split gadget, in the role of Figure 3.6.

The table lists the inner doors. `table_check` verifies all tiles by computation in the kernel.
-/

namespace Doors.Tiles

/-- One value for each side: left, right, bottom, top. -/
abbrev Four := Bool × Bool × Bool × Bool

/-- The value at a side. -/
def Four.get (f : Four) : Side → Bool
  | .left => f.1 | .right => f.2.1 | .bottom => f.2.2.1 | .top => f.2.2.2

/-- The four values of a function. -/
def Four.of (f : Side → Bool) : Four := (f .left, f .right, f .bottom, f .top)

@[simp] theorem Four.get_of (f : Side → Bool) : (Four.of f).get = f := by
  funext s; cases s <;> rfl

/-- The kind of a tile: `nand` or not, and the two classes of ports. For `nand`, the second class is
empty. -/
abbrev Key := Bool × Four × Four

/-- The ports of a tile. -/
def Key.ports (k : Key) (s : Side) : Bool := k.2.1.get s || k.2.2.get s

/-- The four sides. -/
def sides : List Side := [.left, .right, .bottom, .top]

theorem mem_sides (s : Side) : s ∈ sides := by cases s <;> decide

/-- The sets of ports that may open into the tile at the same time. -/
def Key.allowed (k : Key) (S : Side → Bool) : Bool :=
  if k.1 then sides.any fun s => k.2.1.get s && !S s
  else !((sides.any fun s => k.2.1.get s && S s) && sides.any fun s => k.2.2.get s && S s)

/-- The measures of the tiles. -/
def frame : Frame := ⟨2, 12, 5, by decide, by decide, by decide⟩

/-- A vertical door. -/
abbrev v (x y : ℕ) : Ax := ⟨true, x, y⟩
/-- A horizontal door. -/
abbrev h (x y : ℕ) : Ax := ⟨false, x, y⟩

/-- The inner doors of all tiles that need inner doors. -/
def table : List (Key × List Ax) := [
  ((true, (false, false, false, false), (false, false, false, false)),
    [h 5 6, v 5 6]),
  ((true, (true, false, false, false), (false, false, false, false)),
    [h 1 6]),
  ((true, (true, true, false, false), (false, false, false, false)),
    [v 3 5, v 6 5, v 9 5]),
  ((true, (true, true, true, false), (false, false, false, false)),
    [h 5 3, h 5 7, v 3 5, v 9 5]),
  ((true, (true, true, false, true), (false, false, false, false)),
    [h 5 5, h 5 9, v 3 5, v 9 5]),
  ((true, (true, false, true, false), (false, false, false, false)),
    [h 4 5, h 5 3, v 3 5]),
  ((true, (true, false, true, true), (false, false, false, false)),
    [h 5 3, h 5 9, v 3 5, v 7 5]),
  ((true, (true, false, false, true), (false, false, false, false)),
    [h 5 9, v 3 5, v 5 6]),
  ((true, (false, true, false, false), (false, false, false, false)),
    [h 9 6]),
  ((true, (false, true, true, false), (false, false, false, false)),
    [h 5 3, h 6 5, v 9 5]),
  ((true, (false, true, true, true), (false, false, false, false)),
    [h 5 3, h 5 9, v 5 5, v 9 5]),
  ((true, (false, true, false, true), (false, false, false, false)),
    [h 5 9, v 7 6, v 9 5]),
  ((true, (false, false, true, false), (false, false, false, false)),
    [v 6 1]),
  ((true, (false, false, true, true), (false, false, false, false)),
    [h 5 3, h 5 6, h 5 9]),
  ((true, (false, false, false, true), (false, false, false, false)),
    [v 6 9]),
  ((false, (true, false, false, false), (false, true, false, false)),
    [v 3 5, v 6 5, v 9 5]),
  ((false, (true, false, false, false), (false, true, true, false)),
    [h 5 3, v 3 5, v 5 4, v 6 6, v 7 8, v 9 5]),
  ((false, (true, false, false, false), (false, true, false, true)),
    [h 5 9, v 3 5, v 5 6, v 6 4, v 7 2, v 9 5]),
  ((false, (true, false, false, false), (false, false, true, false)),
    [h 4 5, h 5 3, v 3 5]),
  ((false, (true, false, false, false), (false, false, true, true)),
    [h 4 7, h 5 3, h 5 9, h 7 4, v 3 5]),
  ((false, (true, false, false, false), (false, false, false, true)),
    [h 5 9, v 3 5, v 5 6]),
  ((false, (true, true, false, false), (false, false, true, false)),
    [h 5 3, v 3 5, v 4 7, v 7 4, v 9 5]),
  ((false, (true, true, false, false), (false, false, false, true)),
    [h 5 9, v 3 5, v 4 3, v 7 6, v 9 5]),
  ((false, (true, false, true, false), (false, true, false, false)),
    [h 5 3, v 3 5, v 5 8, v 6 6, v 7 4, v 9 5]),
  ((false, (true, false, true, false), (false, false, false, true)),
    [h 4 7, h 5 3, h 5 9, h 6 6, h 8 5, v 3 5]),
  ((false, (true, false, false, true), (false, true, false, false)),
    [h 5 9, v 3 5, v 5 2, v 6 4, v 7 6, v 9 5]),
  ((false, (true, false, false, true), (false, false, true, false)),
    [h 4 5, h 5 3, h 5 9, h 6 6, h 8 7, v 3 5]),
  ((false, (false, true, false, false), (true, false, false, false)),
    [v 3 5, v 6 5, v 9 5]),
  ((false, (false, true, false, false), (true, false, true, false)),
    [h 5 3, v 3 5, v 5 8, v 6 6, v 7 4, v 9 5]),
  ((false, (false, true, false, false), (true, false, false, true)),
    [h 5 9, v 3 5, v 5 2, v 6 4, v 7 6, v 9 5]),
  ((false, (false, true, false, false), (false, false, true, false)),
    [h 5 3, h 6 5, v 9 5]),
  ((false, (false, true, false, false), (false, false, true, true)),
    [h 3 4, h 5 3, h 5 9, h 6 7, v 9 5]),
  ((false, (false, true, false, false), (false, false, false, true)),
    [h 5 9, v 7 6, v 9 5]),
  ((false, (false, true, true, false), (true, false, false, false)),
    [h 5 3, v 3 5, v 5 4, v 6 6, v 7 8, v 9 5]),
  ((false, (false, true, true, false), (false, false, false, true)),
    [h 2 5, h 4 6, h 5 3, h 5 9, h 6 7, v 9 5]),
  ((false, (false, true, false, true), (true, false, false, false)),
    [h 5 9, v 3 5, v 5 6, v 6 4, v 7 2, v 9 5]),
  ((false, (false, true, false, true), (false, false, true, false)),
    [h 2 7, h 4 6, h 5 3, h 5 9, h 6 5, v 9 5]),
  ((false, (false, false, true, false), (true, false, false, false)),
    [h 4 5, h 5 3, v 3 5]),
  ((false, (false, false, true, false), (true, true, false, false)),
    [h 5 3, v 3 5, v 4 7, v 7 4, v 9 5]),
  ((false, (false, false, true, false), (true, false, false, true)),
    [h 4 5, h 5 3, h 5 9, h 6 6, h 8 7, v 3 5]),
  ((false, (false, false, true, false), (false, true, false, false)),
    [h 5 3, h 6 5, v 9 5]),
  ((false, (false, false, true, false), (false, true, false, true)),
    [h 2 7, h 4 6, h 5 3, h 5 9, h 6 5, v 9 5]),
  ((false, (false, false, true, false), (false, false, false, true)),
    [h 5 3, h 5 6, h 5 9]),
  ((false, (false, false, true, true), (true, false, false, false)),
    [h 4 7, h 5 3, h 5 9, h 7 4, v 3 5]),
  ((false, (false, false, true, true), (false, true, false, false)),
    [h 3 4, h 5 3, h 5 9, h 6 7, v 9 5]),
  ((false, (false, false, false, true), (true, false, false, false)),
    [h 5 9, v 3 5, v 5 6]),
  ((false, (false, false, false, true), (true, true, false, false)),
    [h 5 9, v 3 5, v 4 3, v 7 6, v 9 5]),
  ((false, (false, false, false, true), (true, false, true, false)),
    [h 4 7, h 5 3, h 5 9, h 6 6, h 8 5, v 3 5]),
  ((false, (false, false, false, true), (false, true, false, false)),
    [h 5 9, v 7 6, v 9 5]),
  ((false, (false, false, false, true), (false, true, true, false)),
    [h 2 5, h 4 6, h 5 3, h 5 9, h 6 7, v 9 5]),
  ((false, (false, false, false, true), (false, false, true, false)),
    [h 5 3, h 5 6, h 5 9])]

/-- The inner doors of a tile. Tiles that are not in the table have none. -/
def Key.inner (k : Key) : List Ax := ((table.find? fun e => decide (e.1 = k)).map (·.2)).getD []

/-! ### Checking a tile by computation -/

/-- Choose one of the given orientations for each door, without interference. -/
def search (L : ℕ) : List (Ax × List Orientation) → List (Ax × Orientation) → Bool
  | [], _ => true
  | (d, os) :: l, acc => os.any fun o =>
      (acc.all fun x => !x.1.conflict L x.2 d o) && search L l ((d, o) :: acc)

theorem search_iff {L : ℕ} : ∀ {l : List (Ax × List Orientation)} {acc : List (Ax × Orientation)},
    (l.map Prod.fst).Nodup → (search L l acc = true ↔ ∃ w : Ax → Orientation,
      (∀ e ∈ l, w e.1 ∈ e.2) ∧ (∀ x ∈ acc, ∀ e ∈ l, x.1.conflict L x.2 e.1 (w e.1) = false) ∧
        l.Pairwise fun e e' => e.1.conflict L (w e.1) e'.1 (w e'.1) = false)
  | [], acc, _ => by simp [search]
  | (d, os) :: l, acc, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [search, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      search_iff hn.2]
    constructor
    · rintro ⟨o, ho, h1, w, h2, h3, h4⟩
      have hne : ∀ e ∈ l, e.1 ≠ d := fun e he h => hn.1 (List.mem_map.2 ⟨e, he, h⟩)
      refine ⟨Function.update w d o, ?_, ?_, ?_⟩
      · rintro e (_ | ⟨_, he⟩)
        · simpa using ho
        · rw [Function.update_of_ne (hne e he)]; exact h2 e he
      · rintro x hx e (_ | ⟨_, he⟩)
        · simpa using h1 x hx
        · rw [Function.update_of_ne (hne e he)]
          exact h3 x (List.mem_cons_of_mem _ hx) e he
      · refine List.pairwise_cons.2 ⟨fun e he => ?_, h4.imp_of_mem fun he he' h => ?_⟩
        · rw [Function.update_of_ne (hne e he), Function.update_self]
          exact h3 (d, o) List.mem_cons_self e he
        · rwa [Function.update_of_ne (hne _ he), Function.update_of_ne (hne _ he')]
    · rintro ⟨w, h1, h2, h3⟩
      obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h3
      refine ⟨w d, h1 _ List.mem_cons_self, fun x hx => h2 x hx _ List.mem_cons_self, w,
        fun e he => h1 e (List.mem_cons_of_mem _ he), ?_, h4⟩
      rintro x (_ | ⟨_, hx⟩) e he
      · exact h3 e he
      · exact h2 x hx e (List.mem_cons_of_mem _ he)

/-- The doors of a tile with the orientations that they may have. -/
def options (F : Frame) (P S : Side → Bool) (I : List Ax) : List (Ax × List Orientation) :=
  ((sides.filter fun s => P s && S s).map fun s => (F.port s, [⟨s.inward, false⟩, ⟨s.inward, true⟩])) ++
    I.map fun d => (d, [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩])

theorem options_fst {F : Frame} {P S : Side → Bool} {I : List Ax} :
    (options F P S I).map Prod.fst = owned F P S I := by
  simp [options, owned, sides, Function.comp_def]

theorem localOK_iff {F : Frame} {P S : Side → Bool} {I : List Ax} (hn : (owned F P S I).Nodup) :
    LocalOK F P S I ↔ search F.L (options F P S I) [] = true := by
  rw [search_iff (options_fst ▸ hn)]
  have hp (w : Ax → Orientation) :
      ((options F P S I).Pairwise fun e e' => e.1.conflict F.L (w e.1) e'.1 (w e'.1) = false) ↔
        LegalOn F.L (owned F P S I) w := by
    have e : ((options F P S I).map Prod.fst).Pairwise
        (fun d d' : Ax => d.conflict F.L (w d) d' (w d') = false) ↔ _ := List.pairwise_map
    rw [← e, options_fst]
    constructor
    · intro h d hd e he hde
      have : Std.Symm (fun d d' : Ax => d.conflict F.L (w d) d' (w d') = false) :=
        ⟨fun _ _ h => by rwa [Ax.conflict_comm F.hL]⟩
      exact h.forall hd he hde
    · intro h
      exact hn.imp_of_mem fun hd he hde => h _ hd _ he hde
  refine exists_congr fun w => ?_
  rw [hp]
  refine and_congr ?_ (by simp)
  constructor
  · intro h e he
    simp only [options, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true] at he
    rcases he with ⟨s, ⟨-, h1, h2⟩, rfl⟩ | ⟨d, -, rfl⟩
    · have := h s h1 h2
      revert this
      generalize w (F.port s) = o
      obtain ⟨a, b⟩ := o
      rintro rfl
      cases b <;> simp
    · generalize w d = o
      obtain ⟨a, b⟩ := o
      cases a <;> cases b <;> simp
  · intro h s h1 h2
    have := h (F.port s, [⟨s.inward, false⟩, ⟨s.inward, true⟩]) (List.mem_append_left _
      (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨mem_sides s, by simp [h1, h2]⟩, rfl⟩))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h <;> rw [h]

/-- All sets of sides. -/
def allFour : List Four :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].flatMap fun c =>
    [false, true].map fun d => (a, b, c, d)

theorem mem_allFour (f : Four) : f ∈ allFour := by
  obtain ⟨a, b, c, d⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The complete check of a tile. -/
def checkTile (F : Frame) (k : Key) (I : List Ax) : Bool :=
  I.all (innerTest F) && allFour.all fun S =>
    decide (owned F k.ports S.get I).Nodup &&
      (search F.L (options F k.ports S.get I) [] == k.allowed S.get)

set_option maxRecDepth 100000 in
theorem table_check : (table.all fun e => checkTile frame e.1 e.2) = true := by decide +kernel

end Doors.Tiles
