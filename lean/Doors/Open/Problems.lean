import Doors.Problems

/-!
# The open questions of the thesis

The introduction of the thesis leaves the complexity of several problems open. This file contains the
definitions that the answers need in addition to `Doors.Problems`.
-/

namespace Doors.Motion

namespace Floor

variable (F : Floor)

/-- The given placement is legal for doors of the shape `S`: the areas of two different doors do not
touch. For squared doors this is `Floor.LegalSquared`. -/
def Legal (S : Shape) : Prop :=
  Pairwise fun i j => ¬ Interferes S (F.doors.get i).toThreshold (F.doors.get i).toOrientation
    (F.doors.get j).toThreshold (F.doors.get j).toOrientation

/-- No two doors ever need the same border: if a door swings onto a border, then no other door swings onto
it, and no other door has its threshold there. Every legal placement has this property, for all door
shapes. -/
def Apart : Prop :=
  ∀ d ∈ F.doors, ∀ d' ∈ F.doors, d ≠ d' → ∀ e b, OpensInto d e b → d'.border ≠ b ∧ ∀ e', ¬ OpensInto d' e' b

/-! ### Closing doors

The thesis does not say when the agent can close a door. We use the mirror image of the rule for opening: an
open door occupies the border that it swings onto, and it moves back through its opening range to the
threshold. An agent in the opening range pulls it shut. An agent on the other side of the open door pushes it
shut. In both cases no other door may stand on the threshold. -/

/-- One action of an agent who can open and close doors in the given ways. -/
inductive StepOC (allowed : Set Action) : F.State → F.State → Prop
  /-- Walk or open a door, as before. -/
  | step {s s' : F.State} : F.Step allowed s s' → StepOC allowed s s'
  /-- Push an open door shut, from the other side of the border `b` on which it stands. -/
  | pushShut {c e : Cell} {z : Fin F.doors.length → Bool} {i : Fin F.doors.length} {b : Border} :
      .push ∈ allowed → z i = true → OpensInto (F.doors.get i) e b → Between b c e → b ∉ F.walls →
      (∀ j, j ≠ i → ¬ F.DoorOccupies z j (F.doors.get i).border) → StepOC allowed (c, z) (c, Function.update z i false)
  /-- Pull an open door shut, from its opening range. -/
  | pullShut {e : Cell} {z : Fin F.doors.length → Bool} {i : Fin F.doors.length} {b : Border} :
      .pull ∈ allowed → z i = true → OpensInto (F.doors.get i) e b →
      (∀ j, j ≠ i → ¬ F.DoorOccupies z j (F.doors.get i).border) → StepOC allowed (e, z) (e, Function.update z i false)

/-- The agent, who can also close doors, can get from the start to the target. -/
def SolvableOC (allowed : Set Action) : Prop :=
  ∃ z, Relation.ReflTransGen (F.StepOC allowed) (F.start, fun _ => false) (F.target, z)

/-- Well-formed instances of the problems with closing: in addition, no threshold lies on a wall. -/
def ValidOC : Prop := F.Valid ∧ ∀ d ∈ F.doors, d.border ∉ F.walls

end Floor

/-- Push-Open/Close-Doors. -/
def PushOpenCloseDoors : Set Floor := {F | F.ValidOC ∧ F.SolvableOC {.push}}

/-- Pull-Open/Close-Doors. -/
def PullOpenCloseDoors : Set Floor := {F | F.ValidOC ∧ F.SolvableOC {.pull}}

/-- Push/Pull-Open/Close-Doors. -/
def PushPullOpenCloseDoors : Set Floor := {F | F.ValidOC ∧ F.SolvableOC {.push, .pull}}

end Doors.Motion
