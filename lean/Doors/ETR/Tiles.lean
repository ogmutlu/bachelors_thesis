import Doors.ETR.Arith

/-!
# Tiles for the planar layout

The atoms are drawn on a grid. Each row carries the value of one variable as a horizontal wire;
each atom has three columns, carrying its three arguments as vertical wires up to the top row,
where the atom's constraint sits. Where wires cross, the *crossing* tile copies both values with
inequalities only; where a column picks up its row's value, the *tap* tile copies it with
products.

A tile has the names `0` (left corner), `1` (bottom corner), `2` (right corner, the next tile's
left corner), `3` (top corner, the upper tile's bottom corner) and `4, …, 11` (inner variables).
All `x`-coordinates are shifted by one tile width `64`, because the left corner reaches into the
previous tile.
-/

namespace Doors.ETR.StageB

open Doors.ETR

/-- The kinds of tiles. `midK` holds an atom of type `K` on its left, bottom and right corners. -/
inductive TK
  | cross | tap | turnR | turnL | empty | mid0 | mid1 | mid2 | mid3 | mid4
  deriving DecidableEq, Fintype, Repr

/-- The bars of the names `0, …, 11`: left end, right end, height. -/
def TK.bars : TK → List (ℕ × ℕ × ℕ)
  | cross => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (90, 102, 31), (90, 102, 1), (72, 88, 16), (100, 114, 16), (70, 88, 28), (98, 120, 28), (70, 88, 4), (98, 120, 4)]
  | tap => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (64, 127, 24), (100, 100, 14), (102, 102, 14), (104, 104, 14), (106, 106, 14), (108, 108, 14), (110, 110, 14), (112, 112, 14)]
  | turnR => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (74, 126, 8), (100, 100, 14), (102, 102, 14), (104, 104, 14), (106, 106, 14), (108, 108, 14), (110, 110, 14), (112, 112, 14)]
  | turnL => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (64, 104, 8), (100, 100, 14), (102, 102, 14), (104, 104, 14), (106, 106, 14), (108, 108, 14), (110, 110, 14), (112, 112, 14)]
  | empty => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (98, 98, 14), (100, 100, 14), (102, 102, 14), (104, 104, 14), (106, 106, 14), (108, 108, 14), (110, 110, 14), (112, 112, 14)]
  | mid0 => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (98, 98, 14), (100, 100, 14), (102, 102, 14), (104, 104, 14), (106, 106, 14), (108, 108, 14), (110, 110, 14), (112, 112, 14)]
  | mid1 => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (98, 98, 14), (100, 100, 14), (102, 102, 14), (104, 104, 14), (106, 106, 14), (108, 108, 14), (110, 110, 14), (112, 112, 14)]
  | mid2 => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (98, 98, 14), (100, 100, 14), (102, 102, 14), (104, 104, 14), (106, 106, 14), (108, 108, 14), (110, 110, 14), (112, 112, 14)]
  | mid3 => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (98, 98, 14), (100, 100, 14), (102, 102, 14), (104, 104, 14), (106, 106, 14), (108, 108, 14), (110, 110, 14), (112, 112, 14)]
  | mid4 => [(54, 69, 16), (72, 118, 0), (118, 133, 16), (72, 118, 32), (98, 98, 14), (100, 100, 14), (102, 102, 14), (104, 104, 14), (106, 106, 14), (108, 108, 14), (110, 110, 14), (112, 112, 14)]

/-- The constraints: the atom on local names, the bar, and one column per name. -/
def TK.cons : TK → List (Atom × (ℕ × ℕ × ℕ) × List ℕ)
  | cross => [((1, 0, 3, 8), (64, 74, 30), [65, 74, 71]), ((2, 4, 3, 8), (76, 92, 30), [91, 81, 80]), ((2, 0, 6, 8), (66, 76, 22), [67, 72, 75]), ((1, 4, 3, 9), (100, 114, 30), [102, 106, 103]), ((2, 2, 3, 9), (116, 127, 30), [127, 117, 116]), ((1, 2, 7, 9), (104, 126, 22), [119, 108, 107]), ((1, 0, 6, 10), (66, 78, 10), [66, 78, 77]), ((2, 0, 1, 10), (64, 74, 2), [64, 73, 70]), ((1, 5, 1, 10), (76, 92, 2), [90, 79, 76]), ((2, 5, 7, 11), (93, 108, 6), [93, 105, 98]), ((1, 2, 7, 11), (109, 126, 10), [118, 110, 109]), ((1, 5, 1, 11), (100, 114, 2), [101, 104, 100])]
  | tap => [((3, 0, 4, 4), (64, 66, 20), [65, 64]), ((4, 0, 4, 4), (67, 69, 20), [68, 67]), ((3, 4, 2, 2), (118, 121, 20), [119, 118]), ((4, 4, 2, 2), (122, 126, 20), [123, 122]), ((3, 4, 3, 3), (84, 88, 28), [85, 84]), ((4, 4, 3, 3), (94, 98, 28), [95, 94])]
  | turnR => [((3, 1, 4, 4), (74, 76, 4), [75, 74]), ((4, 1, 4, 4), (78, 80, 4), [79, 78]), ((3, 4, 2, 2), (118, 121, 12), [119, 118]), ((4, 4, 2, 2), (122, 125, 12), [123, 122])]
  | turnL => [((3, 1, 4, 4), (84, 86, 4), [85, 84]), ((4, 1, 4, 4), (88, 90, 4), [89, 88]), ((3, 4, 0, 0), (64, 66, 12), [65, 64]), ((4, 4, 0, 0), (67, 69, 12), [68, 67])]
  | empty => []
  | mid0 => [((0, 0, 0, 0), (64, 67, 12), [64])]
  | mid1 => [((1, 0, 1, 2), (64, 124, 8), [64, 72, 118])]
  | mid2 => [((2, 0, 1, 2), (64, 124, 8), [64, 72, 118])]
  | mid3 => [((3, 0, 1, 1), (64, 94, 8), [64, 72])]
  | mid4 => [((4, 0, 1, 1), (64, 94, 8), [64, 72])]

/-- The bar of a name. -/
def TK.bar (k : TK) (v : ℕ) : ℕ × ℕ × ℕ := k.bars.getD v (0, 0, 0)

/-- The arguments of an atom, one per incidence. -/
def names (a : Atom) : List ℕ :=
  if a.1 = 0 then [a.2.1] else if a.1 ≤ 2 then [a.2.1, a.2.2.1, a.2.2.2] else [a.2.1, a.2.2.1]

/-- Two bars at the same height are disjoint. -/
def Apart (b c : ℕ × ℕ × ℕ) : Prop := b.2.2 = c.2.2 → b.2.1 < c.1 ∨ c.2.1 < b.1

instance (b c : ℕ × ℕ × ℕ) : Decidable (Apart b c) := by unfold Apart; infer_instance

/-- The height `h` lies outside the closed range between `a` and `b`. -/
def Outside (h a b : ℕ) : Prop := h < min a b ∨ max a b < h

instance (h a b : ℕ) : Decidable (Outside h a b) := by unfold Outside; infer_instance

/-! ### The drawing of a tile -/

theorem corner_bars : ∀ k : TK, k.bar 0 = (54, 69, 16) ∧ k.bar 1 = (72, 118, 0) ∧ k.bar 2 = (118, 133, 16) ∧
    k.bar 3 = (72, 118, 32) := by decide

theorem inner_bars : ∀ k : TK, ∀ v < 12, 4 ≤ v → 64 ≤ (k.bar v).1 ∧ (k.bar v).1 ≤ (k.bar v).2.1 ∧
    (k.bar v).2.1 < 128 ∧ 0 < (k.bar v).2.2 ∧ (k.bar v).2.2 < 32 := by decide

theorem cons_ok : ∀ k : TK, ∀ c ∈ k.cons, c.1.1 < 5 ∧ (∀ u ∈ names c.1, u < 12) ∧ (names c.1).Nodup ∧
    c.2.2.length = (names c.1).length ∧ 64 ≤ c.2.1.1 ∧ c.2.1.1 ≤ c.2.1.2.1 ∧ c.2.1.2.1 < 128 ∧ 0 < c.2.1.2.2 ∧
    c.2.1.2.2 < 32 ∧ ∀ x ∈ c.2.2, 64 ≤ x ∧ x < 128 := by decide

set_option synthInstance.maxSize 5000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cols_apart : ∀ k : TK, ∀ c ∈ k.cons, ∀ d ∈ k.cons, c ≠ d → ∀ x ∈ c.2.2, x ∉ d.2.2 := by decide

theorem cols_nodup' : ∀ k : TK, ∀ c ∈ k.cons, c.2.2.Nodup := by decide

theorem atom_names : ∀ k : TK, ∀ c ∈ k.cons, c.1.2.1 < 12 ∧ c.1.2.2.1 < 12 ∧ c.1.2.2.2 < 12 := by decide

theorem bar_fst : ∀ k : TK, ∀ v < 12, v ≠ 2 → (k.bar v).1 = 54 → v = 0 := by decide

theorem bar_height : ∀ k : TK, ∀ v < 12, v ≠ 3 → (k.bar v).2.2 = 0 → v = 1 := by decide

theorem bar_le : ∀ k : TK, ∀ v < 12, (k.bar v).1 ≤ (k.bar v).2.1 ∧ (k.bar v).2.2 ≤ 32 := by decide

set_option synthInstance.maxSize 5000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cons_nodup : ∀ k : TK, k.cons.Nodup := by decide

theorem cols_nodup : ∀ k : TK, (k.cons.flatMap fun c => c.2.2).Nodup := by decide

theorem names_apart : ∀ k : TK, ∀ u < 12, ∀ v < 12, u ≠ v → Apart (k.bar u) (k.bar v) := by decide

set_option synthInstance.maxSize 5000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cons_apart : ∀ k : TK, ∀ c ∈ k.cons, ∀ d ∈ k.cons, c ≠ d → Apart c.2.1 d.2.1 := by decide

theorem names_cons_apart : ∀ k : TK, ∀ u < 12, ∀ c ∈ k.cons, Apart (k.bar u) c.2.1 := by decide

set_option synthInstance.maxSize 5000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The column of an incidence reaches both ends, and no other bar of the tile between them. -/
theorem visible : ∀ k : TK, ∀ c ∈ k.cons, ∀ p ∈ (names c.1).zip c.2.2,
    ((k.bar p.1).1 ≤ p.2 ∧ p.2 ≤ (k.bar p.1).2.1) ∧ (c.2.1.1 ≤ p.2 ∧ p.2 ≤ c.2.1.2.1) ∧
      (k.bar p.1).2.2 ≠ c.2.1.2.2 ∧
      (∀ v < 12, v ≠ p.1 → (k.bar v).1 ≤ p.2 → p.2 ≤ (k.bar v).2.1 →
        Outside (k.bar v).2.2 (k.bar p.1).2.2 c.2.1.2.2) ∧
      ∀ d ∈ k.cons, d ≠ c → d.2.1.1 ≤ p.2 → p.2 ≤ d.2.1.2.1 → Outside d.2.1.2.2 (k.bar p.1).2.2 c.2.1.2.2 := by
  decide

end Doors.ETR.StageB
