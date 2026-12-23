import Doors.Open.Problems

/-!
# Floors where some doors are open at first

In the problems of the thesis all doors are closed at first. The variants here also say which doors are
open at the start. No border may be occupied by two doors at the start.
-/

namespace Doors.Motion

open Turing.MultiTapeTM

namespace Floor

variable (F : Floor)

/-- No border is occupied by two doors. -/
def Consistent (z : Fin F.doors.length → Bool) : Prop :=
  ∀ i j, i ≠ j → ∀ b, F.DoorOccupies z i b → ¬ F.DoorOccupies z j b

/-- The agent, who can also close doors, can get from the start to the target when the doors with `true`
in `o` are open at first. -/
def SolvableOCFrom (allowed : Set Action) (o : List Bool) : Prop :=
  ∃ z, Relation.ReflTransGen (F.StepOC allowed) (F.start, fun i => o.getD i false) (F.target, z)

end Floor

/-- A floor, with one bit for each door: `true` if the door is open at the start. -/
abbrev FloorFrom := Floor × List Bool

/-- Encoding of floors with open doors. -/
abbrev encFloorFrom : FloorFrom ↪ List Bool := encProd encFloor encBits

/-- Well-formed instances: a valid floor, one bit for each door, and a consistent start. -/
def WellStarted (x : FloorFrom) : Prop :=
  x.1.ValidOC ∧ x.2.length = x.1.doors.length ∧ x.1.Consistent fun i => x.2.getD i false

/-- Push-Open/Close-Doors, where the given doors are open at first. -/
def PushOpenCloseDoorsFrom : Set FloorFrom := {x | WellStarted x ∧ x.1.SolvableOCFrom {.push} x.2}

/-- Pull-Open/Close-Doors, where the given doors are open at first. -/
def PullOpenCloseDoorsFrom : Set FloorFrom := {x | WellStarted x ∧ x.1.SolvableOCFrom {.pull} x.2}

/-- Push/Pull-Open/Close-Doors, where the given doors are open at first. -/
def PushPullOpenCloseDoorsFrom : Set FloorFrom := {x | WellStarted x ∧ x.1.SolvableOCFrom {.push, .pull} x.2}

end Doors.Motion
