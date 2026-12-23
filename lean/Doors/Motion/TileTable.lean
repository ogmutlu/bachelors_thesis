import Doors.Motion.Runs

/-!
# The tiles for the motion planning problems

A tile has 7 × 7 cells and a port in the middle of some of its sides. Corridors can only be used
from an entrance to an exit. A crossing tile has two entrances and two exits; it can only be used
straight ahead, and only in one of its two directions.

There are three versions. The first is for agents that only push; its doors never interfere. The second
is for agents that push and pull, and the third for agents that only pull. All claims are checked by the
kernel, by exploring all runs in a tile.

In the third version, the two entrance doors of a crossing block the exit doors: the door at the lower
entrance and the door at the right exit swing onto the same border, from both sides, so only one of
them can ever be opened. The same holds for the other two doors.
-/

namespace Doors.Motion

/-- What the agent may do: only push, push and pull, or only pull. -/
inductive Mode
  | push | both | pull
  deriving DecidableEq, Fintype, Repr

/-- The sides of a tile: down, up, left, right. -/
inductive Side
  | D | U | L | R
  deriving DecidableEq, Fintype, Repr

namespace Side

/-- The opposite side. -/
def opp : Side → Side
  | D => U | U => D | L => R | R => L

/-- The cell of the port. -/
def port : Side → Cell
  | D => (3, 0) | U => (3, 6) | L => (0, 3) | R => (6, 3)

/-- All sides. -/
def all : List Side := [D, U, L, R]

theorem mem_all (s : Side) : s ∈ all := by cases s <;> decide

/-- The rotation that moves the lower side to `s`, for cells. -/
def cell : Side → Cell → Cell
  | D, c => c | L, c => (c.2, 6 - c.1) | U, c => (6 - c.1, 6 - c.2) | R, c => (6 - c.2, c.1)

/-- The rotation that moves the lower side to `s`, for sides. -/
def turn : Side → Side → Side
  | D, t => t
  | L, D => L | L, L => U | L, U => R | L, R => D
  | U, t => t.opp
  | R, D => R | R, R => U | R, U => L | R, L => D

end Side

open Side

/-- The kinds of tiles. -/
inductive Kind
  /-- A corridor from `a` to `x`. -/
  | path (a x : Side)
  /-- A corridor from `a` that splits to `x` and `y`. -/
  | fork (a x y : Side)
  /-- Corridors from `a` and `b` that merge to `x`. -/
  | merge (a b x : Side)
  /-- Two crossing corridors: upwards, and to the right or to the left. -/
  | cross (right : Bool)
  /-- The start, with an exit at the lower side. -/
  | start
  /-- The target, with an entrance at the upper side. -/
  | goal
  /-- An unused tile. -/
  | blank
  deriving DecidableEq, Fintype, Repr

namespace Kind

/-- The sides with an entrance. -/
def ins : Kind → List Side
  | path a _ => [a] | fork a _ _ => [a] | merge a b _ => [a, b] | cross r => [D, if r then L else R]
  | start => [] | goal => [U] | blank => []

/-- The sides with an exit. -/
def outs : Kind → List Side
  | path _ x => [x] | fork _ x y => [x, y] | merge _ _ x => [x] | cross r => [U, if r then R else L]
  | start => [D] | goal => [] | blank => []

/-- The exits that can be reached from an entrance, or from the start. -/
def exits : Kind → Option Side → List Side
  | cross r, a => if a = some D then [U] else [if r then R else L]
  | k, _ => k.outs

end Kind

/-! ### Geometry -/

/-- The border of a cell at a side. -/
def borderAt (c : Cell) : Side → Border
  | D => ⟨false, c.1, c.2⟩ | U => ⟨false, c.1, c.2 + 1⟩ | L => ⟨true, c.1, c.2⟩ | R => ⟨true, c.1 + 1, c.2⟩

/-- The border between two neighbouring cells. -/
def borderOf (c c' : Cell) : Border :=
  if c'.1 = c.1 + 1 then ⟨true, c'.1, c.2⟩ else if c.1 = c'.1 + 1 then ⟨true, c.1, c.2⟩
    else if c'.2 = c.2 + 1 then ⟨false, c.1, c'.2⟩ else ⟨false, c.1, c.2⟩

/-- The door at the side `a` of a cell that opens into the cell and swings to the side `b`. -/
def mkDoor (c : Cell) (a b : Side) : Door :=
  ⟨borderAt c a, decide (a = D ∨ a = L), decide (b = U ∨ b = R)⟩

/-- The borders that a path crosses. -/
def crossed : List Cell → List Border
  | c :: c' :: l => borderOf c c' :: crossed (c' :: l)
  | _ => []

/-- The corridors of a tile as paths of cells; `md` selects the version. -/
def corridorPaths (md : Mode) (ins outs : List Side) : List (List Cell) :=
  if md = .push then (ins.map fun s => [(3, 1), (3, 2), (3, 3)].map s.cell) ++
      outs.map fun s => [(3, 0), (3, 1), (3, 2), (3, 3)].map s.cell
  else (ins.flatMap fun s => [[(3, 0), (3, 1)].map s.cell, [(2, 1), (2, 2)].map s.cell]) ++
      (outs.map fun s => [(3, 0), (3, 1), (3, 2)].map s.cell) ++
      [[(2, 2), (2, 3), (2, 4), (3, 4), (4, 4), (4, 3), (4, 2), (3, 2), (2, 2)], [(2, 3), (3, 3), (4, 3)]]

/-- The doors of a corridor tile. -/
def corridorDoors (md : Mode) (ins : List Side) : List Door :=
  ins.map fun s => if md = .push then mkDoor (s.cell (3, 1)) (s.turn D) (s.turn L)
    else mkDoor (s.cell (3, 1)) (s.turn L) (s.turn D)

/-- Reflection of cells for the crossing to the left. -/
def flipCell (r : Bool) (c : Cell) : Cell := if r then c else (6 - c.1, c.2)

/-- Reflection of sides. -/
def flipSide (r : Bool) (s : Side) : Side := if r then s else match s with | L => R | R => L | t => t

/-- The corridors of a crossing. -/
def crossPaths (md : Mode) (r : Bool) : List (List Cell) :=
  (match md with
    | .push => [[(6, 3), (5, 3), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5),
        (2, 5), (3, 5), (3, 6)]]
    | .both => [[(3, 0), (3, 1)], [(4, 1), (4, 2)], [(0, 3), (1, 3)], [(1, 4), (2, 4)],
        [(6, 3), (5, 3), (4, 3), (3, 3), (3, 4), (3, 5), (3, 6)]]
    | .pull => [[(3, 0), (4, 0), (4, 1)], [(3, 1), (3, 2), (4, 2)], [(5, 2), (5, 3), (6, 3)], [(0, 3), (0, 4), (1, 4)],
        [(1, 3), (2, 3), (2, 4)], [(2, 5), (3, 5), (3, 6)], [(3, 2), (3, 3), (2, 3)]] : List (List Cell)).map fun p => p.map (flipCell r)

/-- The doors of a crossing. Each entrance has a door that swings onto the way to the other exit, or, for
agents that only pull, onto the border that the door of the other exit needs. -/
def crossDoors (md : Mode) (r : Bool) : List Door :=
  (match md with
    | .push => [((3, 1), D, R), ((1, 3), L, U)]
    | .both => [((3, 1), R, D), ((4, 3), D, R), ((1, 3), U, L), ((3, 4), L, U)]
    | .pull => [((4, 1), L, U), ((4, 2), R, D), ((1, 4), D, R), ((2, 4), U, L)] : List (Cell × Side × Side)).map
      fun d => mkDoor (flipCell r d.1) (flipSide r d.2.1) (flipSide r d.2.2)

/-- The borders inside a tile that are free. -/
def Kind.free (md : Mode) : Kind → List Border
  | .cross r => (crossPaths md r).flatMap crossed
  | .blank => []
  | k => (corridorPaths md k.ins k.outs).flatMap crossed

/-- The doors of a tile. -/
def Kind.doors (md : Mode) : Kind → List Door
  | .cross r => crossDoors md r
  | k => corridorDoors md k.ins

/-- The borders that are closed for an agent inside the tile. -/
def Kind.closed (md : Mode) (k : Kind) (b : Border) : Prop :=
  b ∉ k.free md ∧ ∀ d ∈ k.doors md, d.border ≠ b

instance (md : Mode) (k : Kind) (b : Border) : Decidable (k.closed md b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ### Exploring all runs -/

/-- The neighbours of a cell with the borders to them. -/
def nbrs (c : Cell) : List (Border × Cell) :=
  [(⟨true, c.1 + 1, c.2⟩, (c.1 + 1, c.2)), (⟨false, c.1, c.2 + 1⟩, (c.1, c.2 + 1))] ++
    (if c.1 = 0 then [] else [(⟨true, c.1, c.2⟩, (c.1 - 1, c.2))]) ++
      if c.2 = 0 then [] else [(⟨false, c.1, c.2⟩, (c.1, c.2 - 1))]

theorem mem_nbrs {b : Border} {c c' : Cell} : (b, c') ∈ nbrs c ↔ Between b c c' := by
  obtain ⟨x, y⟩ := c
  constructor
  · intro h
    simp only [nbrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h) | h
    · exact .inl (.vertical x y)
    · exact .inl (.horizontal x y)
    · split at h
      · simp at h
      · rename_i hx
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
        exact .inr (.vertical x y)
    · split at h
      · simp at h
      · rename_i hy
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy
        exact .inr (.horizontal x y)
  · rintro (h | h) <;> cases h <;> simp [nbrs]

/-- The opening cell of a door with the border it swings to. -/
def opening : Door → Option (Cell × Border)
  | ⟨⟨true, x, y⟩, true, h⟩ => some ((x, y), ⟨false, x, y + h.toNat⟩)
  | ⟨⟨true, x + 1, y⟩, false, h⟩ => some ((x, y), ⟨false, x, y + h.toNat⟩)
  | ⟨⟨false, x, y⟩, true, h⟩ => some ((x, y), ⟨true, x + h.toNat, y⟩)
  | ⟨⟨false, x, y + 1⟩, false, h⟩ => some ((x, y), ⟨true, x + h.toNat, y⟩)
  | _ => none

theorem opening_iff {d : Door} {c : Cell} {b : Border} : opening d = some (c, b) ↔ OpensInto d c b := by
  constructor
  · intro h
    obtain ⟨⟨v, x, y⟩, s, i⟩ := d
    cases v <;> cases s <;> (try cases x) <;> (try cases y) <;> simp only [opening, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> constructor
  · intro h
    cases h
    · rfl
    · rfl
    · rename_i x y h; cases y <;> rfl
    · rfl

/-- The actions of the version. -/
def acts : Mode → Set Action
  | .push => {.push} | .both => {.push, .pull} | .pull => {.pull}

/-- Executable version of `Occ`. -/
def occTest (D O : List Door) (b : Border) : Bool :=
  D.any fun d => if d ∈ O then (match opening d with | some x => decide (x.2 = b) | none => false)
    else decide (d.border = b)

theorem occTest_iff {D O : List Door} {b : Border} : occTest D O b = true ↔ Occ D O b := by
  simp only [occTest, List.any_eq_true, Occ]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  by_cases h : d ∈ O
  · simp only [h, ite_true, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · intro e
      cases ho : opening d with
      | none => rw [ho] at e; simp at e
      | some x => rw [ho] at e; obtain rfl := of_decide_eq_true e; exact ⟨x.1, opening_iff.1 ho⟩
    · rintro ⟨c, hc⟩
      rw [opening_iff.2 hc]
      simp
  · simp [h]

/-- The next states of a run in a tile. -/
def nextStates (md : Mode) (k : Kind) (s : Cell × List Door) : List (Cell × List Door) :=
  ((nbrs s.1).filter fun x => !decide (k.closed md x.1) && !occTest (k.doors md) s.2 x.1).map (fun x => (x.2, s.2)) ++
    ((k.doors md).filter fun d => decide (d ∉ s.2) && (nbrs s.1).any fun x => decide (x.1 = d.border) &&
      match opening d with
      | some o => !occTest (k.doors md) s.2 o.2 && ((!decide (md = .pull) && decide (o.1 = x.2)) || (!decide (md = .push) && decide (o.1 = s.1)))
      | none => false).map fun d => (s.1, d :: s.2)

theorem mem_nextStates {md : Mode} {k : Kind} {s s' : Cell × List Door} :
    s' ∈ nextStates md k s ↔ LStep (k.closed md) (k.doors md) (acts md) s s' := by
  obtain ⟨c, O⟩ := s
  simp only [nextStates, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true]
  have occ : ∀ b, occTest (k.doors md) O b = false ↔ ¬ Occ (k.doors md) O b := by
    intro b; rw [← occTest_iff]; simp
  constructor
  · rintro (⟨⟨b, c'⟩, ⟨h1, h2, h3⟩, rfl⟩ | ⟨d, ⟨h1, h2, ⟨b, c'⟩, h3, h4, h5⟩, rfl⟩)
    · exact .walk (mem_nbrs.1 h1) h2 ((occ _).1 h3)
    · obtain rfl : b = d.border := h4
      cases ho : opening d with
      | none => rw [ho] at h5; simp at h5
      | some o =>
        rw [ho] at h5
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at h5
        refine .open_ h1 h2 (mem_nbrs.1 h3) (opening_iff.1 ho) ((occ _).1 h5.1) ?_
        rcases h5.2 with ⟨hp, e⟩ | ⟨hp, e⟩
        · exact .inl ⟨e, by cases md <;> simp [acts] at hp ⊢⟩
        · exact .inr ⟨e, by cases md <;> simp [acts] at hp ⊢⟩
  · intro h
    cases h with
    | @walk _ c' _ b h1 h2 h3 => exact .inl ⟨(b, c'), ⟨mem_nbrs.2 h1, h2, (occ _).2 h3⟩, rfl⟩
    | @open_ _ c' e _ d b h1 h2 h3 h4 h5 h6 =>
      refine .inr ⟨d, ⟨h1, h2, (d.border, c'), mem_nbrs.2 h3, rfl, ?_⟩, rfl⟩
      rw [opening_iff.2 h4]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
      refine ⟨(occ _).2 h5, ?_⟩
      rcases h6 with ⟨e, ha⟩ | ⟨e, ha⟩
      · exact .inl ⟨by rintro rfl; simp [acts] at ha, e⟩
      · exact .inr ⟨by rintro rfl; simp [acts] at ha, e⟩

/-- Breadth-first search. -/
def search (md : Mode) (k : Kind) : ℕ → List (Cell × List Door) → List (Cell × List Door) → List (Cell × List Door)
  | 0, _, seen => seen
  | n + 1, front, seen =>
    let new := ((front.flatMap (nextStates md k)).filter fun s => decide (s ∉ seen)).dedup
    if new = [] then seen else search md k n new (new ++ seen)

/-- The states that a run can reach from a cell with some open doors. -/
def reach (md : Mode) (k : Kind) (s : Cell × List Door) : List (Cell × List Door) := search md k 60 [s] [s]

theorem search_sound {md : Mode} {k : Kind} {P : Cell × List Door → Prop}
    (hP : ∀ s s', P s → LStep (k.closed md) (k.doors md) (acts md) s s' → P s') : ∀ n front seen,
      (∀ s ∈ front, P s) → (∀ s ∈ seen, P s) → ∀ s ∈ search md k n front seen, P s
  | 0, _, _, _, h => h
  | n + 1, front, seen, h1, h2 => by
    unfold search
    simp only
    split
    · exact h2
    · have h : ∀ s ∈ ((front.flatMap (nextStates md k)).filter fun s => decide (s ∉ seen)).dedup, P s := by
        intro s hs
        obtain ⟨s', a1, a2⟩ := List.mem_flatMap.1 (List.mem_filter.1 (List.mem_dedup.1 hs)).1
        exact hP _ _ (h1 s' a1) (mem_nextStates.1 a2)
      exact search_sound hP n _ _ h fun s hs => (List.mem_append.1 hs).elim (h s) (h2 s)

theorem reach_sound {md : Mode} {k : Kind} {s s' : Cell × List Door} (h : s' ∈ reach md k s) :
    Relation.ReflTransGen (LStep (k.closed md) (k.doors md) (acts md)) s s' :=
  search_sound (P := Relation.ReflTransGen (LStep (k.closed md) (k.doors md) (acts md)) s)
    (fun _ _ h h' => h.tail h') _ _ _ (by simpa using Relation.ReflTransGen.refl) (by simpa using Relation.ReflTransGen.refl) s' h

/-- The list is closed under steps. -/
def closedTest (md : Mode) (k : Kind) (l : List (Cell × List Door)) : Bool :=
  l.all fun s => (nextStates md k s).all fun s' => decide (s' ∈ l)

/-! ### The checks -/

/-- The cell where a run begins. -/
def entry : Option Side → Cell
  | some a => a.port | none => (3, 3)

/-- The ways into a tile. -/
def Kind.entries : Kind → List (Option Side)
  | .start => [none] | k => k.ins.map some

/-- A border inside the tile. -/
def Border.Inner (b : Border) : Prop :=
  if b.vertical then 1 ≤ b.x ∧ b.x ≤ 6 ∧ b.y ≤ 6 else b.x ≤ 6 ∧ 1 ≤ b.y ∧ b.y ≤ 6

instance (b : Border) : Decidable b.Inner := by unfold Border.Inner; infer_instance

/-- The kinds that are used. -/
def usedKinds : List Kind :=
  [.path D U, .path U D, .path L R, .path R L, .path L D, .path U L, .path R D, .path U R, .path L U, .path D R,
    .path R U, .path D L, .fork D U R, .fork D U L, .fork L U R, .fork U L R, .merge D R U, .merge D L U,
    .merge L D R, .merge L R D, .cross true, .cross false, .start, .goal, .blank]

/-- A run that enters an unused tile can only leave it through the exits. -/
def FirstOk (md : Mode) (k : Kind) (a : Option Side) (l : List (Cell × List Door)) : Prop :=
  closedTest md k l = true ∧ (entry a, []) ∈ l ∧
    (∀ s ∈ l, ∀ t ∈ Side.all, s.1 = t.port → some t = a ∨ t ∈ k.exits a) ∧ ∀ x ∈ k.exits a, ∃ s ∈ l, s.1 = x.port

instance (md : Mode) (k : Kind) (a : Option Side) (l : List (Cell × List Door)) : Decidable (FirstOk md k a l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A run that enters a used tile again can only leave it where it has already been. -/
def SecondOk (md : Mode) (k : Kind) (a : Option Side) (x a' : Side) (O : List Door) (l : List (Cell × List Door)) :
    Prop :=
  closedTest md k l = true ∧ (a'.port, O) ∈ l ∧
    ∀ s ∈ l, ∀ t ∈ Side.all, s.1 = t.port → some t = a ∨ t = x ∨ t = a'

instance (md : Mode) (k : Kind) (a : Option Side) (x a' : Side) (O : List Door) (l : List (Cell × List Door)) :
    Decidable (SecondOk md k a x a' O l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **First visit.** -/
theorem first_visit : ∀ md, ∀ k ∈ usedKinds, ∀ a ∈ k.entries, FirstOk md k a (reach md k (entry a, [])) := by
  decide +kernel

/-- **Second visit.** -/
theorem second_visit : ∀ md, ∀ k ∈ usedKinds, ∀ a ∈ k.entries, ∀ s ∈ reach md k (entry a, []), ∀ x ∈ k.exits a,
    s.1 = x.port → ∀ a' ∈ k.ins, some a' ≠ a → SecondOk md k a x a' s.2 (reach md k (a'.port, s.2)) := by
  decide +kernel

/-- The target can be reached. -/
theorem goal_reach : ∀ md, ∃ s ∈ reach md .goal (entry (some U), []), s.1 = (3, 3) := by decide +kernel

/-- Doors stay inside their tile. -/
theorem doors_inner : ∀ md, ∀ k ∈ usedKinds, (∀ d ∈ k.doors md, d.border.Inner ∧
    ∃ o ∈ opening d, o.2.Inner ∧ o.1.1 ≤ 6 ∧ o.1.2 ≤ 6) ∧ ((k.doors md).map Door.border).Nodup ∧
      (∀ d ∈ k.doors md, ∀ d' ∈ k.doors md, ∀ o ∈ opening d, d'.border ≠ o.2) ∧ ∀ b ∈ k.free md, b.Inner := by
  decide +kernel

end Doors.Motion
