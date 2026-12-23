import Doors.Tiles.Moves

/-!
# The tiles of Chapter 4

All doors have length 4 and a tile has side 24. There are straight wires, bends, OR tiles (no more than
two of the three doors open into the tile) and AND tiles. The AND tiles contain the repaired AND gadget
of `Doors.Gadgets.And`, possibly rotated or reflected, with one transport door towards each port.

Every tile comes with a resting state for each allowed set of ports, and with the moves that lead from
one resting state to the next when a port door leaves. `motion_check` verifies everything by
computation in the kernel.
-/

namespace Doors.Tiles

open Relation

/-- The data of a tile. Orientations are numbers: 0, 1 for right or down, 2, 3 for left or up; odd
numbers have the hinge at the upper or right end. They are listed in the order of `owned`. -/
structure TileData where
  /-- The kind of the tile. -/
  key : Key
  /-- The inner doors. -/
  inner : List Ax
  /-- The resting state for each allowed set of ports. -/
  rest : List (Four × List ℕ)
  /-- For a set of ports and a port in it, the moves from the resting state without this port to the
  resting state with it. A move is the index of a door and its new orientation. If no moves are listed,
  the resting states agree. -/
  moves : List ((Four × Side) × List (ℕ × ℕ))

/-- The measures of the tiles. -/
def motionFrame : Frame := ⟨4, 24, 10, by decide, by decide, by decide⟩

/-- The tiles of Chapter 4. -/
def motionTable : List TileData := [
  ⟨(true, (true, true, false, false), (false, false, false, false)),
    [v 6 10, v 12 10, v 18 10],
    [((false, false, false, false), [2, 3, 2]), ((true, false, false, false), [0, 1, 0, 0]), ((false, true, false, false), [2, 2, 3, 2])],
    [(((true, false, false, false), .left), [(2, 0), (1, 0), (0, 1)])]⟩,
  ⟨(true, (false, false, true, true), (false, false, false, false)),
    [h 10 6, h 10 12, h 10 18],
    [((false, false, false, false), [1, 0, 1]), ((false, false, true, false), [3, 2, 2, 2]), ((false, false, false, true), [0, 1, 0, 1])],
    [(((false, false, true, false), .bottom), [(2, 2), (1, 2), (0, 2)])]⟩,
  ⟨(true, (true, false, false, true), (false, false, false, false)),
    [v 6 10, v 10 12, h 10 18],
    [((false, false, false, false), [2, 3, 1]), ((true, false, false, false), [1, 0, 0, 2]), ((false, false, false, true), [0, 2, 3, 1])],
    [(((true, false, false, false), .left), [(2, 2), (1, 0), (0, 0)])]⟩,
  ⟨(true, (false, true, false, true), (false, false, false, false)),
    [v 18 10, v 14 12, h 10 18],
    [((false, false, false, false), [0, 1, 0]), ((false, true, false, false), [3, 2, 3, 3]), ((false, false, false, true), [0, 0, 1, 0])],
    [(((false, true, false, false), .right), [(2, 3), (1, 3), (0, 2)])]⟩,
  ⟨(true, (true, false, true, false), (false, false, false, false)),
    [v 6 10, v 10 8, h 10 6],
    [((false, false, false, false), [2, 2, 3]), ((true, false, false, false), [0, 1, 0, 1]), ((false, false, true, false), [3, 2, 2, 3])],
    [(((true, false, false, false), .left), [(2, 1), (1, 0), (0, 1)])]⟩,
  ⟨(true, (false, true, true, false), (false, false, false, false)),
    [v 18 10, v 14 8, h 10 6],
    [((false, false, false, false), [1, 0, 2]), ((false, true, false, false), [2, 3, 2, 1]), ((false, false, true, false), [2, 1, 0, 2])],
    [(((false, true, false, false), .right), [(2, 1), (1, 2), (0, 3)])]⟩,
  ⟨(true, (true, true, false, true), (false, false, false, false)),
    [v 6 10, v 18 10, h 10 10, h 10 18],
    [((false, false, false, false), [2, 3, 1, 0]), ((true, false, false, false), [0, 1, 3, 1, 2]), ((false, true, false, false), [3, 2, 3, 1, 0]), ((false, false, false, true), [1, 2, 3, 1, 0]), ((true, true, false, false), [0, 3, 1, 3, 1, 2]), ((true, false, false, true), [0, 1, 1, 0, 1, 1]), ((false, true, false, true), [3, 1, 2, 3, 1, 0])],
    [(((true, false, false, false), .left), [(3, 2), (0, 1)]), (((true, false, false, true), .top), [(2, 0), (4, 1)]), (((true, true, false, false), .left), [(4, 2), (1, 1)]), (((true, false, false, true), .left), [(2, 0), (4, 1), (1, 1)])]⟩,
  ⟨(true, (true, true, true, false), (false, false, false, false)),
    [v 6 10, v 18 10, h 10 14, h 10 6],
    [((false, false, false, false), [3, 2, 3, 2]), ((true, false, false, false), [0, 0, 2, 3, 1]), ((false, true, false, false), [2, 3, 2, 3, 2]), ((false, false, true, false), [3, 3, 2, 3, 2]), ((true, true, false, false), [0, 2, 0, 2, 3, 1]), ((true, false, true, false), [0, 3, 0, 0, 3, 3]), ((false, true, true, false), [2, 3, 3, 2, 3, 2])],
    [(((true, false, false, false), .left), [(3, 1), (0, 0)]), (((true, false, true, false), .bottom), [(2, 0), (4, 3)]), (((true, true, false, false), .left), [(4, 1), (1, 0)]), (((true, false, true, false), .left), [(2, 0), (4, 3), (1, 0)])]⟩,
  ⟨(false, (false, false, false, true), (true, true, false, false)),
    [h 7 13, h 2 15, h 5 18, v 9 19, v 19 9, v 14 10],
    [((false, false, false, false), [2, 2, 2, 0, 3, 2]), ((true, false, false, false), [1, 2, 2, 2, 0, 3, 2]), ((false, true, false, false), [3, 2, 2, 2, 0, 3, 2]), ((false, false, false, true), [0, 1, 0, 1, 3, 0, 1]), ((true, true, false, false), [1, 3, 2, 2, 2, 0, 3, 2])],
    [(((false, false, false, true), .top), [(1, 0), (4, 0), (5, 1), (0, 1), (2, 1), (3, 3)])]⟩,
  ⟨(false, (false, false, true, false), (true, true, false, false)),
    [h 7 11, h 2 9, h 5 6, v 9 1, v 19 11, v 14 10],
    [((false, false, false, false), [0, 0, 0, 1, 2, 3]), ((true, false, false, false), [0, 0, 0, 0, 1, 2, 3]), ((false, true, false, false), [2, 0, 0, 0, 1, 2, 3]), ((false, false, true, false), [3, 2, 3, 3, 3, 1, 1]), ((true, true, false, false), [0, 2, 0, 0, 0, 1, 2, 3])],
    [(((false, false, true, false), .bottom), [(1, 3), (4, 1), (5, 1), (0, 2), (2, 3), (3, 3)])]⟩,
  ⟨(false, (true, false, false, false), (false, true, false, true)),
    [v 10 9, v 8 14, v 5 11, v 19 12, h 13 12, h 9 19],
    [((false, false, false, false), [3, 3, 3, 3, 0, 1]), ((true, false, false, false), [0, 0, 0, 0, 0, 3, 3]), ((false, true, false, false), [2, 3, 3, 3, 3, 0, 1]), ((false, false, false, true), [0, 3, 3, 3, 3, 0, 1]), ((false, true, false, true), [2, 0, 3, 3, 3, 3, 0, 1])],
    [(((true, false, false, false), .left), [(3, 0), (4, 3), (0, 0), (5, 3), (1, 0), (2, 0)])]⟩,
  ⟨(false, (false, true, false, false), (true, false, false, true)),
    [v 14 9, v 16 14, v 19 11, v 5 12, h 7 12, h 11 19],
    [((false, false, false, false), [0, 1, 1, 1, 1, 1]), ((true, false, false, false), [0, 0, 1, 1, 1, 1, 1]), ((false, true, false, false), [3, 2, 2, 2, 3, 3, 3]), ((false, false, false, true), [1, 0, 1, 1, 1, 1, 1]), ((true, false, false, true), [0, 1, 0, 1, 1, 1, 1, 1])],
    [(((false, true, false, false), .right), [(3, 3), (4, 3), (0, 2), (5, 3), (1, 2), (2, 2)])]⟩,
  ⟨(false, (true, false, false, false), (false, true, true, false)),
    [v 10 11, v 8 6, v 5 9, v 19 8, h 13 12, h 9 5],
    [((false, false, false, false), [2, 2, 3, 2, 2, 3]), ((true, false, false, false), [0, 1, 0, 1, 1, 1, 0]), ((false, true, false, false), [2, 2, 2, 3, 2, 2, 3]), ((false, false, true, false), [3, 2, 2, 3, 2, 2, 3]), ((false, true, true, false), [2, 3, 2, 2, 3, 2, 2, 3])],
    [(((true, false, false, false), .left), [(3, 1), (4, 1), (0, 1), (5, 0), (1, 0), (2, 1)])]⟩,
  ⟨(false, (false, true, false, false), (true, false, true, false)),
    [v 14 11, v 16 6, v 19 9, v 5 8, h 7 12, h 11 5],
    [((false, false, false, false), [1, 0, 1, 0, 2, 2]), ((true, false, false, false), [1, 1, 0, 1, 0, 2, 2]), ((false, true, false, false), [2, 3, 2, 3, 2, 1, 1]), ((false, false, true, false), [2, 1, 0, 1, 0, 2, 2]), ((true, false, true, false), [1, 2, 1, 0, 1, 0, 2, 2])],
    [(((false, true, false, false), .right), [(3, 2), (5, 1), (1, 2), (4, 1), (0, 3), (2, 3)])]⟩]

/-- Orientations as numbers. -/
def ori : ℕ → Orientation
  | 0 => ⟨false, false⟩ | 1 => ⟨false, true⟩ | 2 => ⟨true, false⟩ | _ => ⟨true, true⟩

/-- Look up the data of a kind. -/
def tileData (k : Key) : TileData := (motionTable.find? fun e => decide (e.key = k)).getD ⟨k, [], [], []⟩

/-- The resting state of a tile. -/
def motionRest (k : Key) (S : Four) (d : Ax) : Orientation :=
  let t := tileData k
  let l := (owned motionFrame k.ports S.get t.inner).zip ((t.rest.find? fun e => decide (e.1 = S)).elim [] (·.2))
  ((l.find? fun e => decide (e.1 = d)).elim default fun e => ori e.2)

/-- The kinds of tiles of Chapter 4. -/
def motionGood (k : Key) : Bool := decide (k = .empty) || motionTable.any fun e => decide (e.key = k)

/-- Test whether a state of a tile is legal. -/
def okTest (F : Frame) (P S : Side → Bool) (I : List Ax) (w : Ax → Orientation) : Bool :=
  (sides.all fun s => !(P s && S s) || ((w (F.port s)).side == s.inward)) &&
    let l := (owned F P S I).map fun d => (d, w d)
    l.all fun x => l.all fun y => decide (x.1 = y.1) || !x.1.conflict F.L x.2 y.1 y.2

theorem okTest_iff {F : Frame} {P S : Side → Bool} {I : List Ax} {w : Ax → Orientation} :
    okTest F P S I w = true ↔ TileOK F P S I w := by
  rw [okTest, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · rw [List.all_eq_true]
    constructor
    · intro h s h1 h2
      simpa [h1, h2] using h s (mem_sides s)
    · intro h s _
      cases h1 : P s <;> cases h2 : S s <;> simp
      exact h s h1 h2
  · simp only [List.all_eq_true, List.forall_mem_map, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', LegalOn]
    exact forall₂_congr fun d _ => forall₂_congr fun e _ => or_iff_not_imp_left

/-- Test whether the moves lead from `w` to `v` through legal states. -/
def movesTest (F : Frame) (P S : Side → Bool) (I : List Ax) (v : Ax → Orientation) :
    List (Ax × Orientation) → (Ax → Orientation) → Bool
  | [], w => (owned F P S I).all fun d => decide (w d = v d)
  | m :: l, w => okTest F P S I (Function.update w m.1 m.2) &&
      movesTest F P S I v l (Function.update w m.1 m.2)

theorem moves_of_test {F : Frame} {P S : Side → Bool} {I : List Ax} {v : Ax → Orientation}
    (hv : TileOK F P S I v) : ∀ {l : List (Ax × Orientation)} {w : Ax → Orientation},
      TileOK F P S I w → movesTest F P S I v l w = true → ReflTransGen (LStep F P S I) w v
  | [], w, hw, h => by
    rw [movesTest, List.all_eq_true] at h
    exact .single ⟨hw, hv, F.port .left, fun e he _ => of_decide_eq_true (h e he)⟩
  | m :: l, w, hw, h => by
    rw [movesTest, Bool.and_eq_true] at h
    have h1 := okTest_iff.1 h.1
    refine .head ⟨hw, h1, m.1, fun e _ hne => ?_⟩ (moves_of_test hv h1 h.2)
    rw [Function.update_of_ne hne]

/-- The moves of a tile when the port `s` joins the other ports in `S`. -/
def motionMoves (k : Key) (S : Four) (s : Side) : List (Ax × Orientation) :=
  let t := tileData k
  ((t.moves.find? fun e => decide (e.1 = (S, s))).elim [] (·.2)).map fun m =>
    ((owned motionFrame k.ports (S.erase s).get t.inner).getD m.1 (motionFrame.port s), ori m.2)

/-- The complete check of a kind of tiles. -/
def motionCheck (k : Key) : Bool :=
  allFour.all fun S => !k.allowed S.get || !(sides.all fun s => !S.get s || k.ports s) ||
    (okTest motionFrame k.ports S.get (tileData k).inner (motionRest k S) &&
      sides.all fun s => !(k.ports s && S.get s) ||
        movesTest motionFrame k.ports (S.erase s).get (tileData k).inner (motionRest k S)
          (motionMoves k S s) (motionRest k (S.erase s)))

set_option maxRecDepth 100000 in
theorem motion_tiles : (motionTable.all fun e => checkTile motionFrame e.key (tileData e.key).inner) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem motion_check : (motionTable.all fun e => motionCheck e.key) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem motion_empty : checkTile motionFrame .empty (tileData .empty).inner = true ∧
    motionCheck .empty = true ∧ (tileData .empty).inner = [] := by decide +kernel

theorem motion_of_good {k : Key} (hk : motionGood k = true) {S : Four} (hS : k.allowed S.get = true)
    (hp : ∀ t, S.get t = true → k.ports t = true) :
    TileOK motionFrame k.ports S.get (tileData k).inner (motionRest k S) ∧
      ∀ s, k.ports s = true → S.get s = true → movesTest motionFrame k.ports (S.erase s).get
        (tileData k).inner (motionRest k S) (motionMoves k S s) (motionRest k (S.erase s)) = true := by
  have hc : motionCheck k = true := by
    rw [motionGood, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hk
    rcases hk with rfl | ⟨e, he, hk⟩
    · exact motion_empty.2.1
    · obtain rfl := of_decide_eq_true hk
      exact List.all_eq_true.1 motion_check e he
  have h := List.all_eq_true.1 hc S (mem_allFour S)
  have hp' : (sides.all fun s => !S.get s || k.ports s) = true := by
    refine List.all_eq_true.2 fun t _ => ?_
    cases ht : S.get t
    · rfl
    · simp [hp t ht]
  rw [hS, hp', Bool.not_true, Bool.false_or, Bool.false_or, Bool.and_eq_true] at h
  refine ⟨okTest_iff.1 h.1, fun s h1 h2 => ?_⟩
  have := List.all_eq_true.1 h.2 s (mem_sides s)
  rwa [h1, h2, Bool.and_self, Bool.not_true, Bool.false_or] at this

/-- **The tiles of Chapter 4** with their resting states and moves. -/
def motionTiles : MovingTiles where
  F := motionFrame
  inner k := (tileData k).inner
  good := motionGood
  check k hk := by
    rw [motionGood, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hk
    rcases hk with rfl | ⟨e, he, hk⟩
    · exact motion_empty.1
    · obtain rfl := of_decide_eq_true hk
      exact List.all_eq_true.1 motion_tiles e he
  empty := motion_empty.2.2
  rest := motionRest
  rest_ok k hk S hS hp := (motion_of_good hk hS hp).1
  rest_move k hk S s hS hs hs' hp := by
    obtain ⟨h1, h2⟩ := motion_of_good hk hS hp
    have hsub : ∀ t, (S.erase s).get t = true → S.get t = true := by
      intro t ht; rw [Four.erase, Four.get_of, Bool.and_eq_true] at ht; exact ht.1
    have hS' : k.allowed (S.erase s).get = true := k.allowed_mono (fun t _ => hsub t) hS
    have h3 := (motion_of_good hk hS' fun t ht => hp t (hsub t ht)).1
    exact moves_of_test (h1.mono fun t _ => hsub t) h3 (h2 s hs hs')

end Doors.Tiles
