import Mathlib

/-!
# Motion planning through doors (thesis, Chapter 5)

The floor is a grid of unit cells, each named by its lower left corner. Walls and door thresholds
are borders between cells. The agent walks through free borders and opens doors; doors are never
closed again.
-/

namespace Doors.Motion

/-- A cell, named by its lower left corner. -/
abbrev Cell := ℕ × ℕ

/-- A cell border: the unit segment that starts at `(x, y)` and goes up (`vertical`) or right. -/
structure Border where
  /-- Whether the border is vertical. -/
  vertical : Bool
  /-- The `x`-coordinate of the lower or left endpoint. -/
  x : ℕ
  /-- The `y`-coordinate of the lower or left endpoint. -/
  y : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Two cells are neighbours through a border. The first cell lies left of or below it. -/
inductive Separates : Border → Cell → Cell → Prop
  | vertical (x y : ℕ) : Separates ⟨true, x + 1, y⟩ (x, y) (x + 1, y)
  | horizontal (x y : ℕ) : Separates ⟨false, x, y + 1⟩ (x, y) (x, y + 1)

/-- The border `b` is the common border of the cells `c` and `c'`. -/
def Between (b : Border) (c c' : Cell) : Prop := Separates b c c' ∨ Separates b c' c

/-- A door on a cell border. -/
structure Door where
  /-- The threshold. -/
  border : Border
  /-- `true` if the door opens rightwards or upwards, `false` for leftwards or downwards. -/
  side : Bool
  /-- `true` if the hinge is at the upper or right end of the threshold. -/
  hinge : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `OpensInto d c b`: the opening range of `d` is the cell `c`, and when open the door occupies
the border `b`, which is perpendicular to the threshold and contains the hinge. -/
inductive OpensInto : Door → Cell → Border → Prop
  | right (x y : ℕ) (h : Bool) :
      OpensInto ⟨⟨true, x, y⟩, true, h⟩ (x, y) ⟨false, x, y + h.toNat⟩
  | left (x y : ℕ) (h : Bool) :
      OpensInto ⟨⟨true, x + 1, y⟩, false, h⟩ (x, y) ⟨false, x, y + h.toNat⟩
  | up (x y : ℕ) (h : Bool) :
      OpensInto ⟨⟨false, x, y⟩, true, h⟩ (x, y) ⟨true, x + h.toNat, y⟩
  | down (x y : ℕ) (h : Bool) :
      OpensInto ⟨⟨false, x, y + 1⟩, false, h⟩ (x, y) ⟨true, x + h.toNat, y⟩

/-- An instance of the motion planning problems: doors, walls, a start and a target cell. -/
structure Floor where
  /-- The doors, with their thresholds and orientations. -/
  doors : List Door
  /-- The walls. -/
  walls : List Border
  /-- The start cell. -/
  start : Cell
  /-- The target cell. -/
  target : Cell
  deriving DecidableEq, Repr, Inhabited

/-- What the agent may do with a door. -/
inductive Action
  | push | pull
  deriving DecidableEq, Repr

namespace Floor

variable (F : Floor)

/-- The agent's cell and, for each door, whether it is open. -/
abbrev State := Cell × (Fin F.doors.length → Bool)

/-- Door `i` occupies the border `b`: its threshold when closed, the perpendicular border at its
hinge when open. -/
def DoorOccupies (z : Fin F.doors.length → Bool) (i : Fin F.doors.length) (b : Border) : Prop :=
  if z i then ∃ c, OpensInto (F.doors.get i) c b else (F.doors.get i).border = b

/-- A border is free if neither a wall nor a door occupies it. -/
def Free (z : Fin F.doors.length → Bool) (b : Border) : Prop :=
  b ∉ F.walls ∧ ∀ i, ¬ F.DoorOccupies z i b

/-- One action of the agent, who may use the given kinds of door openings. -/
inductive Step (allowed : Set Action) : F.State → F.State → Prop
  /-- Walk to a neighbouring cell through a free border. -/
  | walk {c c' : Cell} {z : Fin F.doors.length → Bool} {b : Border} :
      Between b c c' → F.Free z b → Step allowed (c, z) (c', z)
  /-- Push a closed door on a border of the agent's cell that opens away from the agent. The
  border it swings onto must not be occupied by a door, but it may be a wall. -/
  | push {c c' : Cell} {z : Fin F.doors.length → Bool} {i : Fin F.doors.length} {b : Border} :
      .push ∈ allowed → z i = false → Between (F.doors.get i).border c c' →
      OpensInto (F.doors.get i) c' b → (∀ j, ¬ F.DoorOccupies z j b) →
      Step allowed (c, z) (c, Function.update z i true)
  /-- Pull a closed door on a border of the agent's cell that opens towards the agent. -/
  | pull {c c' : Cell} {z : Fin F.doors.length → Bool} {i : Fin F.doors.length} {b : Border} :
      .pull ∈ allowed → z i = false → Between (F.doors.get i).border c c' →
      OpensInto (F.doors.get i) c b → (∀ j, ¬ F.DoorOccupies z j b) →
      Step allowed (c, z) (c, Function.update z i true)

/-- The agent can get from the start to the target when all doors are closed at first. -/
def Solvable (allowed : Set Action) : Prop :=
  ∃ z, Relation.ReflTransGen (F.Step allowed) (F.start, fun _ => false) (F.target, z)

/-- The border `b` lies in the closed rectangle `[x₀, x₁] × [y₀, y₁]`. -/
def _root_.Doors.Motion.Border.InBox (b : Border) (x₀ y₀ x₁ y₁ : ℕ) : Prop :=
  x₀ ≤ b.x ∧ y₀ ≤ b.y ∧
    (if b.vertical then b.x ≤ x₁ ∧ b.y < y₁ else b.x < x₁ ∧ b.y ≤ y₁)

/-- A rectangle whose whole boundary consists of walls contains all doors, all walls, the start and
the target. -/
def Enclosed : Prop :=
  ∃ x₀ y₀ x₁ y₁, x₀ < x₁ ∧ y₀ < y₁ ∧
    (∀ x, x₀ ≤ x → x < x₁ → ⟨false, x, y₀⟩ ∈ F.walls ∧ ⟨false, x, y₁⟩ ∈ F.walls) ∧
    (∀ y, y₀ ≤ y → y < y₁ → ⟨true, x₀, y⟩ ∈ F.walls ∧ ⟨true, x₁, y⟩ ∈ F.walls) ∧
    (∀ b ∈ F.walls, b.InBox x₀ y₀ x₁ y₁) ∧ (∀ d ∈ F.doors, d.border.InBox x₀ y₀ x₁ y₁) ∧
    (∀ c ∈ [F.start, F.target], x₀ ≤ c.1 ∧ c.1 < x₁ ∧ y₀ ≤ c.2 ∧ c.2 < y₁)

/-- Well-formed instances: enclosed by walls, with at most one door per threshold. -/
def Valid : Prop := F.Enclosed ∧ (F.doors.map Door.border).Nodup

end Floor

/-- **Definition 5.1**, Push-Open-Doors. -/
def PushOpenDoors : Set Floor := {F | F.Valid ∧ F.Solvable {.push}}

/-- Push/Pull-Open-Doors (Section 5.2). -/
def PushPullOpenDoors : Set Floor := {F | F.Valid ∧ F.Solvable {.push, .pull}}

/-- Pull-Open-Doors (Section 5.2); the thesis proves membership in NP only. -/
def PullOpenDoors : Set Floor := {F | F.Valid ∧ F.Solvable {.pull}}

end Doors.Motion
