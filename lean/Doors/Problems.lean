import Doors.Library
import Doors.Placement
import Doors.Motion
import Doors.Triangles

/-!
# The decision problems of the thesis

A decision problem is the set of its YES-instances, together with a binary encoding of instances.
Malformed instances are NO-instances.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Encodings -/

/-- Grid points as pairs of binary numbers. -/
abbrev encPoint : ℕ × ℕ ↪ List Bool := encProd encNat encNat

/-- Integer points as pairs of signed binary numbers. -/
abbrev encIntPoint : ℤ × ℤ ↪ List Bool := encProd encIntBin encIntBin

/-- Encoding of thresholds. -/
enc_structure encThreshold : Threshold where
  a : encPoint, b : encPoint

/-- Encoding of orientations. -/
enc_structure encOrientation : Orientation where
  side : encBool, hinge : encBool

/-! ### Chapter 3: placement -/

/-- **Definition 3.1**, DoorPlacement. -/
def DoorPlacement : Set (List Threshold) :=
  {D | ValidThresholds D ∧ ∃ p : Placement D, Legal .circular D p}

/-- **Definition 3.7**, SquaredDoorPlacement. -/
def SquaredDoorPlacement : Set (List Threshold) :=
  {D | ValidThresholds D ∧ ∃ s : Fin D.length → Bool, Legal .squared D (sidePlacement s)}

/-- The threshold is horizontal or vertical and has length `L`. -/
def Threshold.IsAxisParallel (d : Threshold) (L : ℕ) : Prop :=
  (d.a.2 = d.b.2 ∧ (d.b.1 = d.a.1 + L ∨ d.a.1 = d.b.1 + L)) ∨
    (d.a.1 = d.b.1 ∧ (d.b.2 = d.a.2 + L ∨ d.a.2 = d.b.2 + L))

/-- DoorPlacement restricted to horizontal and vertical thresholds of length `L`. -/
def AxisDoorPlacement (L : ℕ) : Set (List Threshold) :=
  {D | D ∈ DoorPlacement ∧ ∀ d ∈ D, d.IsAxisParallel L}

/-- Two options per object (Remarks 3.9 and 4.10). The function `conflict` says whether two objects
interfere when each is placed with the given option; the choice `s` is legal if no two do. -/
def TwoOptionLegal {α : Type} (conflict : (α × Bool) × (α × Bool) → Bool) (D : List α)
    (s : Fin D.length → Bool) : Prop :=
  ∀ i j, i ≠ j → conflict ((D.get i, s i), (D.get j, s j)) = false

/-- The placement problem with two options per object. -/
def TwoOptionPlacement {α : Type} (conflict : (α × Bool) × (α × Bool) → Bool) : Set (List α) :=
  {D | ∃ s, TwoOptionLegal conflict D s}

/-! ### Chapter 4: replacement and reconfiguration -/

/-- The value at each position, read from a list. -/
def readList {α : Type} [Inhabited α] {n : ℕ} (l : List α) : Fin n → α := fun i => l.getD i default

/-- An instance of SquaredDoorReplacement: thresholds, the opening sides of the doors, and the
index of the door to reverse. -/
structure SquaredReplacementInstance where
  /-- The thresholds. -/
  thresholds : List Threshold
  /-- The opening side of each door. -/
  sides : List Bool
  /-- The door to reverse. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `SquaredReplacementInstance`. -/
enc_structure encSquaredReplacement : SquaredReplacementInstance where
  thresholds : (encList encThreshold), sides : (encList encBool), target : encNat

/-- An instance of SquaredDoorReconfiguration: thresholds and two placements. -/
structure SquaredReconfigurationInstance where
  /-- The thresholds. -/
  thresholds : List Threshold
  /-- The opening sides at the start. -/
  start : List Bool
  /-- The opening sides to be reached. -/
  goal : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `SquaredReconfigurationInstance`. -/
enc_structure encSquaredReconfiguration : SquaredReconfigurationInstance where
  thresholds : (encList encThreshold), start : (encList encBool), goal : (encList encBool)

/-- Legality of squared doors in terms of their sides. -/
def SquaredLegal (D : List Threshold) (s : Fin D.length → Bool) : Prop :=
  Legal .squared D (sidePlacement s)

/-- **Definition 4.1**, SquaredDoorReplacement. -/
def SquaredDoorReplacement : Set SquaredReplacementInstance :=
  {x | ValidThresholds x.thresholds ∧ x.sides.length = x.thresholds.length ∧
    SquaredLegal x.thresholds (readList x.sides) ∧
    ∃ h : x.target < x.thresholds.length, ∃ s, Reaches (SquaredLegal x.thresholds)
      (readList x.sides) s ∧ s ⟨x.target, h⟩ ≠ readList x.sides ⟨x.target, h⟩}

/-- SquaredDoorReconfiguration (before Corollary 4.6). -/
def SquaredDoorReconfiguration : Set SquaredReconfigurationInstance :=
  {x | ValidThresholds x.thresholds ∧ x.start.length = x.thresholds.length ∧
    x.goal.length = x.thresholds.length ∧ SquaredLegal x.thresholds (readList x.start) ∧
    Reaches (SquaredLegal x.thresholds) (readList x.start) (readList x.goal)}

/-- The replacement problem with two options per object: the objects, the chosen options, and the
index of the object whose option is to be changed. -/
def TwoOptionReplacement {α : Type} (conflict : (α × Bool) × (α × Bool) → Bool) :
    Set (List α × List Bool × ℕ) :=
  {x | x.2.1.length = x.1.length ∧ TwoOptionLegal conflict x.1 (readList x.2.1) ∧
    ∃ h : x.2.2 < x.1.length, ∃ s, Reaches (TwoOptionLegal conflict x.1) (readList x.2.1) s ∧
      s ⟨x.2.2, h⟩ ≠ readList x.2.1 ⟨x.2.2, h⟩}

/-- An instance of DoorReplacement. -/
structure ReplacementInstance where
  /-- The thresholds. -/
  thresholds : List Threshold
  /-- The orientation of each door. -/
  placement : List Orientation
  /-- The door to be replaced. -/
  target : ℕ
  /-- Its desired orientation. -/
  goal : Orientation
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `ReplacementInstance`. -/
enc_structure encReplacement : ReplacementInstance where
  thresholds : (encList encThreshold), placement : (encList encOrientation), target : encNat,
  goal : encOrientation

/-- An instance of DoorReconfiguration. -/
structure ReconfigurationInstance where
  /-- The thresholds. -/
  thresholds : List Threshold
  /-- The orientations at the start. -/
  start : List Orientation
  /-- The orientations to be reached. -/
  goal : List Orientation
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `ReconfigurationInstance`. -/
enc_structure encReconfiguration : ReconfigurationInstance where
  thresholds : (encList encThreshold), start : (encList encOrientation),
  goal : (encList encOrientation)

/-- **Definition 4.11**, DoorReplacement. -/
def DoorReplacement : Set ReplacementInstance :=
  {x | ValidThresholds x.thresholds ∧ x.placement.length = x.thresholds.length ∧
    Legal .circular x.thresholds (readList x.placement) ∧
    ∃ h : x.target < x.thresholds.length, ∃ p : Placement x.thresholds,
      Reaches (Legal .circular x.thresholds) (readList x.placement) p ∧ p ⟨x.target, h⟩ = x.goal}

/-- DoorReconfiguration (before Corollary 4.16). -/
def DoorReconfiguration : Set ReconfigurationInstance :=
  {x | ValidThresholds x.thresholds ∧ x.start.length = x.thresholds.length ∧
    x.goal.length = x.thresholds.length ∧ Legal .circular x.thresholds (readList x.start) ∧
    Reaches (Legal .circular x.thresholds) (readList x.start) (readList x.goal)}

/-- DoorReplacement restricted to horizontal and vertical thresholds of length `L`. -/
def AxisDoorReplacement (L : ℕ) : Set ReplacementInstance :=
  {x | x ∈ DoorReplacement ∧ ∀ d ∈ x.thresholds, d.IsAxisParallel L}

/-! ### Chapter 4: the 2-SAT problems -/

/-- The majority of three truth values. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- A move flips one variable of `φ` and must keep `φ` satisfied. -/
def FlipStep (φ : CNF ℕ) (s t : ℕ → Bool) : Prop :=
  φ.eval t = true ∧ ∃ x ∈ φ.vars, t = Function.update s x (!s x)

/-- A formula with two assignments, each given by the list of its true variables. -/
structure SatReconfigurationInstance where
  /-- The formula. -/
  formula : CNF ℕ
  /-- The variables that are true at the start. -/
  start : List ℕ
  /-- The variables that are true at the end. -/
  goal : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `SatReconfigurationInstance`. -/
enc_structure encSatReconfiguration : SatReconfigurationInstance where
  formula : encCNF, start : (encList encNat), goal : (encList encNat)

/-- The assignment that makes exactly the listed variables true. -/
def trueOn (l : List ℕ) : ℕ → Bool := fun x => decide (x ∈ l)

/-- **Definition 4.2**, 2-SAT Reconfiguration. -/
def TwoSatReconfiguration : Set SatReconfigurationInstance :=
  {x | (∀ c ∈ x.formula, c.length ≤ 2) ∧ x.formula.eval (trueOn x.start) = true ∧
    x.formula.eval (trueOn x.goal) = true ∧
    ∃ t, Relation.ReflTransGen (FlipStep x.formula) (trueOn x.start) t ∧
      ∀ v ∈ x.formula.vars, t v = trueOn x.goal v}

/-- A formula with an assignment and a variable. -/
structure VariableFlipInstance where
  /-- The formula. -/
  formula : CNF ℕ
  /-- The variables that are true at the start. -/
  start : List ℕ
  /-- The variable to flip. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `VariableFlipInstance`. -/
enc_structure encVariableFlip : VariableFlipInstance where
  formula : encCNF, start : (encList encNat), target : encNat

/-- **Definition 4.7**, VariableFlip 2-SAT. -/
def VariableFlipTwoSat : Set VariableFlipInstance :=
  {x | (∀ c ∈ x.formula, c.length ≤ 2) ∧ x.formula.eval (trueOn x.start) = true ∧
    x.target ∈ x.formula.vars ∧
    ∃ t, Relation.ReflTransGen (FlipStep x.formula) (trueOn x.start) t ∧
      t x.target ≠ trueOn x.start x.target}

/-! ### Chapter 5: motion planning -/

namespace Motion

/-- Encoding of cell borders. -/
enc_structure encBorder : Border where
  vertical : encBool, x : encNat, y : encNat

/-- Encoding of doors. -/
enc_structure encDoor : Door where
  border : encBorder, side : encBool, hinge : encBool

/-- Encoding of floors. -/
enc_structure encFloor : Floor where
  doors : (encList encDoor), walls : (encList encBorder), start : encPoint, target : encPoint

/-- The threshold of a door as a segment in the plane, and its orientation in the sense of
Chapter 2. The direction of vertical thresholds is chosen by the convention of `Orientation`. -/
def Door.toThreshold (d : Door) : Threshold :=
  if d.border.vertical then ⟨(d.border.x, d.border.y), (d.border.x, d.border.y + 1)⟩
  else ⟨(d.border.x, d.border.y), (d.border.x + 1, d.border.y)⟩

/-- See `Door.toThreshold`. -/
def Door.toOrientation (d : Door) : Orientation :=
  ⟨if d.border.vertical then !d.side else d.side, d.hinge⟩

/-- The initial placement of the floor is legal for squared doors. This is stronger than legality
for circular or triangular doors, whose regions are contained in the squared ones. -/
def Floor.LegalSquared (F : Floor) : Prop :=
  Pairwise fun i j => ¬ Interferes .squared (F.doors.get i).toThreshold (F.doors.get i).toOrientation
    (F.doors.get j).toThreshold (F.doors.get j).toOrientation

end Motion

/-! ### Chapter 6: real triangles -/

namespace Real

/-- Encoding of triangles. -/
enc_structure encTriangle : Triangle where
  apex : encIntPoint, p : encIntPoint, q : encIntPoint

/-- Encoding of the instances of RealTriangularDoorPlacement. -/
enc_structure encInstance : Instance where
  shiftable : (encList (encProd encTriangle encPoint)), rotatable : (encList encTriangle)

end Real

/-- **Definition 6.2**, the class `∃ℝ`: problems that reduce to ETR in polynomial time. -/
def ExistsR {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PolyTimeReducible enc encBits A ETR}

/-- **Definition 6.2**, `∃ℝ`-hardness: ETR reduces to the problem in polynomial time. -/
def ExistsRHard {α : Type} (enc : α ↪ List Bool) (A : Set α) : Prop :=
  PolyTimeReducible encBits enc ETR A

/-- `∃ℝ`-completeness. -/
def ExistsRComplete {α : Type} (enc : α ↪ List Bool) (A : Set α) : Prop :=
  A ∈ ExistsR enc ∧ ExistsRHard enc A

end Doors
