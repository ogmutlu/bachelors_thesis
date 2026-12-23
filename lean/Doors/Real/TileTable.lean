import Doors.Real.Pieces

/-!
# The tiles of the reduction for Theorem 6.7

Every tile is a square of side 128. Values travel through the tiles in four lanes, as pushes from one
triangle to the next. The tables list the pieces of every tile and the contacts that transmit a push.
-/

namespace Doors.Real

/-- The direction in which a value travels. -/
inductive Lane
  | R | L | U | D
  deriving DecidableEq, Fintype, Repr

/-- The tiles. -/
inductive Kind
  /-- No triangles. -/
  | empty
  /-- One lane. -/
  | straight (l : Lane)
  /-- The middle of a variable: a lane to the right and a lane to the left. -/
  | belt
  /-- As `belt`, with an additional lane up or down that transmits `t` or (`neg`) `7 - t`. -/
  | port (up neg : Bool)
  /-- The left end of a variable; `one` fixes the value `1`. -/
  | leftCap (one : Bool)
  /-- The right end of a variable. -/
  | rightCap
  /-- From a vertical lane (`up` or down) to the right or left. -/
  | turn (up right : Bool)
  /-- Three values of sum at most `15` (`ge`) or `6`; the middle one arrives from below if `up`. -/
  | sum (up ge : Bool)
  /-- Two values with a condition on a product. -/
  | inv (ge : Bool)
  deriving DecidableEq, Fintype, Repr

instance : Inhabited Piece := ⟨⟨0, 0, 8, 8, none, none⟩⟩

/-- The pieces of a tile. -/
def pieces : Kind → List Piece
  | .empty => []
  | .straight .R => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨120, 72, 8, 8, some (0, false), none⟩, ⟨8, 72, 48, 48, some (0, false), none⟩,
      ⟨56, 72, 48, 48, some (0, false), none⟩, ⟨104, 72, 16, 16, some (0, false), none⟩]
  | .straight .L => [⟨121, 56, -8, -8, some (0, true), none⟩, ⟨1, 56, -8, -8, some (0, true), none⟩, ⟨113, 56, -48, -48, some (0, true), none⟩,
      ⟨65, 56, -48, -48, some (0, true), none⟩, ⟨17, 56, -16, -16, some (0, true), none⟩]
  | .straight .U => [⟨72, 0, 8, 8, none, some (0, false)⟩, ⟨72, 120, 8, 8, none, some (0, false)⟩, ⟨72, 8, 48, 48, none, some (0, false)⟩,
      ⟨72, 56, 48, 48, none, some (0, false)⟩, ⟨72, 104, 16, 16, none, some (0, false)⟩]
  | .straight .D => [⟨56, 121, -8, -8, none, some (0, true)⟩, ⟨56, 1, -8, -8, none, some (0, true)⟩, ⟨56, 113, -48, -48, none, some (0, true)⟩,
      ⟨56, 65, -48, -48, none, some (0, true)⟩, ⟨56, 17, -16, -16, none, some (0, true)⟩]
  | .belt => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (0, true), none⟩, ⟨120, 72, 8, 8, some (0, false), none⟩,
      ⟨1, 56, -8, -8, some (0, true), none⟩, ⟨8, 72, 48, 48, some (0, false), none⟩, ⟨56, 72, 48, 48, some (0, false), none⟩,
      ⟨104, 72, 16, 16, some (0, false), none⟩, ⟨113, 56, -48, -48, some (0, true), none⟩, ⟨65, 56, -48, -48, some (0, true), none⟩,
      ⟨17, 56, -16, -16, some (0, true), none⟩]
  | .port true false => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (0, true), none⟩, ⟨120, 72, 8, 8, some (0, false), none⟩,
      ⟨1, 56, -8, -8, some (0, true), none⟩, ⟨72, 120, 8, 8, none, some (0, false)⟩, ⟨8, 72, 40, 40, some (0, false), none⟩,
      ⟨48, 72, 32, 32, some (0, false), none⟩, ⟨80, 104, -32, -32, none, some (0, false)⟩, ⟨80, 72, 32, 32, some (0, false), none⟩,
      ⟨112, 72, 8, 8, some (0, false), none⟩, ⟨72, 104, 16, 16, none, some (0, false)⟩, ⟨113, 56, -48, -48, some (0, true), none⟩,
      ⟨65, 56, -48, -48, some (0, true), none⟩, ⟨17, 56, -16, -16, some (0, true), none⟩]
  | .port true true => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (0, true), none⟩, ⟨120, 72, 8, 8, some (0, false), none⟩,
      ⟨1, 56, -8, -8, some (0, true), none⟩, ⟨72, 120, 8, 8, none, some (0, true)⟩, ⟨8, 72, 33, 33, some (0, false), none⟩,
      ⟨73, 72, -32, 32, some (0, false), none⟩, ⟨48, 104, 32, -32, none, some (0, true)⟩, ⟨73, 72, 16, 16, some (0, false), none⟩,
      ⟨89, 72, 31, 31, some (0, false), none⟩, ⟨72, 104, 16, 16, none, some (0, true)⟩, ⟨113, 56, -48, -48, some (0, true), none⟩,
      ⟨65, 56, -48, -48, some (0, true), none⟩, ⟨17, 56, -16, -16, some (0, true), none⟩]
  | .port false false => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (0, true), none⟩, ⟨120, 72, 8, 8, some (0, false), none⟩,
      ⟨1, 56, -8, -8, some (0, true), none⟩, ⟨56, 1, -8, -8, none, some (0, true)⟩, ⟨8, 72, 48, 48, some (0, false), none⟩,
      ⟨56, 72, 48, 48, some (0, false), none⟩, ⟨104, 72, 16, 16, some (0, false), none⟩, ⟨113, 56, -40, -40, some (0, true), none⟩,
      ⟨73, 56, -32, -32, some (0, true), none⟩, ⟨48, 17, 32, 32, none, some (0, true)⟩, ⟨41, 56, -32, -32, some (0, true), none⟩,
      ⟨9, 56, -8, -8, some (0, true), none⟩, ⟨56, 17, -16, -16, none, some (0, true)⟩]
  | .port false true => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (0, true), none⟩, ⟨120, 72, 8, 8, some (0, false), none⟩,
      ⟨1, 56, -8, -8, some (0, true), none⟩, ⟨56, 1, -8, -8, none, some (0, false)⟩, ⟨8, 72, 48, 48, some (0, false), none⟩,
      ⟨56, 72, 48, 48, some (0, false), none⟩, ⟨104, 72, 16, 16, some (0, false), none⟩, ⟨113, 56, -33, -33, some (0, true), none⟩,
      ⟨48, 56, 32, -32, some (0, true), none⟩, ⟨80, 17, -32, 32, none, some (0, false)⟩, ⟨48, 56, -16, -16, some (0, true), none⟩,
      ⟨32, 56, -31, -31, some (0, true), none⟩, ⟨56, 17, -16, -16, none, some (0, false)⟩]
  | .leftCap false => [⟨121, 56, -8, -8, some (0, true), none⟩, ⟨120, 72, 8, 8, some (0, false), none⟩, ⟨113, 56, -40, -40, some (0, true), none⟩,
      ⟨73, 56, -32, -32, some (0, true), none⟩, ⟨41, 40, -24, 24, some (0, true), none⟩, ⟨24, 64, 24, -24, none, some (0, false)⟩,
      ⟨32, 64, 24, 24, none, some (0, false)⟩, ⟨56, 88, -24, -24, some (0, false), none⟩, ⟨56, 72, 32, 32, some (0, false), none⟩,
      ⟨88, 72, 32, 32, some (0, false), none⟩]
  | .leftCap true => [⟨121, 56, -8, -8, some (0, true), none⟩, ⟨120, 72, 8, 8, some (0, false), none⟩, ⟨113, 56, -40, -40, some (0, true), none⟩,
      ⟨73, 56, -32, -32, some (0, true), none⟩, ⟨41, 40, -24, 24, some (0, true), none⟩, ⟨24, 64, 24, -24, none, some (0, false)⟩,
      ⟨32, 65, 24, 24, none, none⟩, ⟨56, 88, -24, -24, some (0, false), none⟩, ⟨56, 72, 32, 32, some (0, false), none⟩,
      ⟨88, 72, 32, 32, some (0, false), none⟩]
  | .rightCap => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨1, 56, -8, -8, some (0, true), none⟩, ⟨8, 72, 40, 40, some (0, false), none⟩,
      ⟨48, 72, 32, 32, some (0, false), none⟩, ⟨80, 88, 24, -24, some (0, false), none⟩, ⟨104, 57, -24, 24, none, some (0, true)⟩,
      ⟨96, 57, -24, -24, none, some (0, true)⟩, ⟨65, 40, 24, 24, some (0, true), none⟩, ⟨65, 56, -32, -32, some (0, true), none⟩,
      ⟨33, 56, -32, -32, some (0, true), none⟩]
  | .turn true true => [⟨72, 0, 8, 8, none, some (0, false)⟩, ⟨120, 72, 8, 8, some (0, false), none⟩, ⟨72, 8, 40, 40, none, some (0, false)⟩,
      ⟨72, 48, 32, 32, none, some (0, false)⟩, ⟨104, 80, -32, -32, some (0, false), none⟩, ⟨104, 72, 16, 16, some (0, false), none⟩]
  | .turn true false => [⟨72, 0, 8, 8, none, some (0, false)⟩, ⟨1, 56, -8, -8, some (0, true), none⟩, ⟨72, 8, 32, 32, none, some (0, false)⟩,
      ⟨80, 40, -32, 32, none, some (0, false)⟩, ⟨41, 72, 32, -32, some (0, true), none⟩, ⟨41, 56, -40, -40, some (0, true), none⟩]
  | .turn false true => [⟨56, 121, -8, -8, none, some (0, true)⟩, ⟨120, 72, 8, 8, some (0, false), none⟩, ⟨56, 113, -32, -32, none, some (0, true)⟩,
      ⟨48, 81, 32, -32, none, some (0, true)⟩, ⟨80, 56, -32, 32, some (0, false), none⟩, ⟨80, 72, 40, 40, some (0, false), none⟩]
  | .turn false false => [⟨56, 121, -8, -8, none, some (0, true)⟩, ⟨1, 56, -8, -8, some (0, true), none⟩, ⟨56, 113, -40, -40, none, some (0, true)⟩,
      ⟨56, 73, -32, -32, none, some (0, true)⟩, ⟨17, 48, 32, 32, some (0, true), none⟩, ⟨17, 56, -16, -16, some (0, true), none⟩]
  | .sum true false => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (2, true), none⟩, ⟨72, 0, 8, 8, none, some (1, false)⟩,
      ⟨8, 72, 40, 40, some (0, false), none⟩, ⟨48, 40, 64, 64, some (0, false), some (1, false)⟩, ⟨72, 8, 32, 32, none, some (1, false)⟩,
      ⟨113, 70, -32, -32, some (2, true), none⟩]
  | .sum true true => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (2, true), none⟩, ⟨72, 0, 8, 8, none, some (1, false)⟩,
      ⟨8, 72, 40, 40, some (0, false), none⟩, ⟨48, 40, 64, 64, some (0, false), some (1, false)⟩, ⟨72, 8, 32, 32, none, some (1, false)⟩,
      ⟨113, 79, -32, -32, some (2, true), none⟩]
  | .sum false false => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (2, true), none⟩, ⟨56, 121, -8, -8, none, some (1, true)⟩,
      ⟨113, 56, -40, -40, some (2, true), none⟩, ⟨73, 81, -64, -64, some (2, true), some (1, true)⟩, ⟨56, 113, -32, -32, none, some (1, true)⟩,
      ⟨8, 58, 32, 32, some (0, false), none⟩]
  | .sum false true => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (2, true), none⟩, ⟨56, 121, -8, -8, none, some (1, true)⟩,
      ⟨113, 56, -40, -40, some (2, true), none⟩, ⟨73, 81, -64, -64, some (2, true), some (1, true)⟩, ⟨56, 113, -32, -32, none, some (1, true)⟩,
      ⟨8, 49, 32, 32, some (0, false), none⟩]
  | .inv false => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (2, true), none⟩, ⟨8, 72, 40, 40, some (0, false), none⟩,
      ⟨48, 72, 5, 5, some (0, false), none⟩, ⟨53, 81, 9, -9, some (0, false), none⟩, ⟨62, 65, -9, 9, none, some (0, true)⟩,
      ⟨62, 65, -9, -9, none, some (0, true)⟩, ⟨46, 61, 11, 11, some (0, true), none⟩, ⟨46, 61, -11, 11, some (0, true), none⟩,
      ⟨32, 72, 14, -14, some (0, true), none⟩, ⟨113, 56, -40, -40, some (2, true), none⟩, ⟨73, 56, -16, -16, some (2, true), none⟩,
      ⟨57, 56, -10, -10, some (2, true), none⟩, ⟨47, 56, -7, -7, some (2, true), none⟩, ⟨42, 48, 6, 6, none, some (2, true)⟩]
  | .inv true => [⟨0, 72, 8, 8, some (0, false), none⟩, ⟨121, 56, -8, -8, some (2, true), none⟩, ⟨8, 72, 15, 15, some (0, false), none⟩,
      ⟨23, 96, 32, -32, some (0, false), none⟩, ⟨47, 65, -16, 16, none, some (0, true)⟩, ⟨38, 65, 20, -20, none, some (0, true)⟩,
      ⟨113, 56, -48, -48, some (2, true), none⟩, ⟨65, 42, -24, 24, some (2, true), none⟩]

/-- The contacts that transmit pushes, with their directions. -/
def links : Kind → List (ℕ × ℕ × (ℤ × ℤ))
  | .empty => []
  | .straight .R => [(0, 2, (1, 0)), (2, 3, (1, 0)), (3, 4, (1, 0)), (4, 1, (1, 0))]
  | .straight .L => [(0, 2, (-1, 0)), (2, 3, (-1, 0)), (3, 4, (-1, 0)), (4, 1, (-1, 0))]
  | .straight .U => [(0, 2, (0, 1)), (2, 3, (0, 1)), (3, 4, (0, 1)), (4, 1, (0, 1))]
  | .straight .D => [(0, 2, (0, -1)), (2, 3, (0, -1)), (3, 4, (0, -1)), (4, 1, (0, -1))]
  | .belt => [(0, 4, (1, 0)), (4, 5, (1, 0)), (5, 6, (1, 0)), (6, 2, (1, 0)), (1, 7, (-1, 0)), (7, 8, (-1, 0)), (8, 9, (-1, 0)), (9, 3, (-1, 0))]
  | .port true false => [(0, 5, (1, 0)), (5, 6, (1, 0)), (6, 8, (1, 0)), (8, 9, (1, 0)), (9, 2, (1, 0)), (6, 7, (1, 1)), (7, 10, (0, 1)), (10, 4, (0, 1)), (1, 11, (-1, 0)), (11, 12, (-1, 0)), (12, 13, (-1, 0)), (13, 3, (-1, 0))]
  | .port true true => [(0, 5, (1, 0)), (5, 6, (1, 0)), (6, 8, (1, 0)), (8, 9, (1, 0)), (9, 2, (1, 0)), (6, 7, (-1, 1)), (7, 10, (0, 1)), (10, 4, (0, 1)), (1, 11, (-1, 0)), (11, 12, (-1, 0)), (12, 13, (-1, 0)), (13, 3, (-1, 0))]
  | .port false false => [(0, 5, (1, 0)), (5, 6, (1, 0)), (6, 7, (1, 0)), (7, 2, (1, 0)), (1, 8, (-1, 0)), (8, 9, (-1, 0)), (9, 11, (-1, 0)), (11, 12, (-1, 0)), (12, 3, (-1, 0)), (9, 10, (-1, -1)), (10, 13, (0, -1)), (13, 4, (0, -1))]
  | .port false true => [(0, 5, (1, 0)), (5, 6, (1, 0)), (6, 7, (1, 0)), (7, 2, (1, 0)), (1, 8, (-1, 0)), (8, 9, (-1, 0)), (9, 11, (-1, 0)), (11, 12, (-1, 0)), (12, 3, (-1, 0)), (9, 10, (1, -1)), (10, 13, (0, -1)), (13, 4, (0, -1))]
  | .leftCap false => [(0, 2, (-1, 0)), (2, 3, (-1, 0)), (3, 4, (-1, 0)), (4, 5, (-1, 1)), (5, 6, (0, 1)), (6, 7, (1, 1)), (7, 8, (1, 0)), (8, 9, (1, 0)), (9, 1, (1, 0))]
  | .leftCap true => [(0, 2, (-1, 0)), (2, 3, (-1, 0)), (3, 4, (-1, 0)), (4, 5, (-1, 1)), (5, 6, (0, 1)), (6, 7, (1, 1)), (7, 8, (1, 0)), (8, 9, (1, 0)), (9, 1, (1, 0))]
  | .rightCap => [(0, 2, (1, 0)), (2, 3, (1, 0)), (3, 4, (1, 0)), (4, 5, (1, -1)), (5, 6, (0, -1)), (6, 7, (-1, -1)), (7, 8, (-1, 0)), (8, 9, (-1, 0)), (9, 1, (-1, 0))]
  | .turn true true => [(0, 2, (0, 1)), (2, 3, (0, 1)), (3, 4, (1, 1)), (4, 5, (1, 0)), (5, 1, (1, 0))]
  | .turn true false => [(0, 2, (0, 1)), (2, 3, (0, 1)), (3, 4, (-1, 1)), (4, 5, (-1, 0)), (5, 1, (-1, 0))]
  | .turn false true => [(0, 2, (0, -1)), (2, 3, (0, -1)), (3, 4, (1, -1)), (4, 5, (1, 0)), (5, 1, (1, 0))]
  | .turn false false => [(0, 2, (0, -1)), (2, 3, (0, -1)), (3, 4, (-1, -1)), (4, 5, (-1, 0)), (5, 1, (-1, 0))]
  | .sum true false => [(0, 3, (1, 0)), (3, 4, (1, 0)), (4, 6, (1, 1)), (2, 5, (0, 1)), (5, 4, (0, 1)), (1, 6, (-1, 0))]
  | .sum true true => [(0, 3, (1, 0)), (3, 4, (1, 0)), (4, 6, (1, 1)), (2, 5, (0, 1)), (5, 4, (0, 1)), (1, 6, (-1, 0))]
  | .sum false false => [(1, 3, (-1, 0)), (3, 4, (-1, 0)), (4, 6, (-1, -1)), (2, 5, (0, -1)), (5, 4, (0, -1)), (0, 6, (1, 0))]
  | .sum false true => [(1, 3, (-1, 0)), (3, 4, (-1, 0)), (4, 6, (-1, -1)), (2, 5, (0, -1)), (5, 4, (0, -1)), (0, 6, (1, 0))]
  | .inv false => [(0, 2, (1, 0)), (2, 3, (1, 0)), (3, 4, (1, 0)), (4, 5, (1, -1)), (5, 6, (0, -1)), (6, 7, (-1, -1)), (7, 8, (-1, 0)), (8, 9, (-1, 1)), (1, 10, (-1, 0)), (10, 11, (-1, 0)), (11, 12, (-1, 0)), (12, 13, (-1, 0)), (13, 14, (-1, -1))]
  | .inv true => [(0, 2, (1, 0)), (2, 3, (1, 0)), (3, 4, (1, -1)), (4, 5, (0, -1)), (1, 6, (-1, 0)), (6, 7, (-1, 0))]

/-- Conditions on the values under which the pieces fit. -/
def side : Kind → List Piece.LForm
  | .leftCap true => [(-1, 1, 0, 0), (1, -1, 0, 0)]
  | .sum _ false => [(-6, 1, 1, 1)]
  | .sum _ true => [(-15, 1, 1, 1)]
  | _ => []

/-- The piece with a given index. -/
def pieceAt (k : Kind) (i : ℕ) : Piece := (pieces k).getD i default

theorem legs_pieces : ∀ k, ∀ A ∈ pieces k, Legs A.leg := by decide +kernel

/-- **All pieces of a tile fit**, under the side conditions. -/
theorem sepOk_pieces : ∀ k, (pieces k).Pairwise fun A B => Piece.sepOk (side k) A B = true ∨
    Piece.sepOk (side k) B A = true := by decide +kernel

/-- **The contacts transmit pushes.** -/
theorem contactOk_links : ∀ k, ∀ c ∈ links k, c.1 ≠ c.2.1 ∧ c.1 < (pieces k).length ∧
    c.2.1 < (pieces k).length ∧ Piece.contactOk c.2.2 (pieceAt k c.1) (pieceAt k c.2.1) = true := by
  decide +kernel

end Doors.Real
