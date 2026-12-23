import Doors.Geometry

/-!
# Triangular doors with real shifts and rotations (thesis, Chapter 6)

Here doors may touch: only their *interiors* must be disjoint.
-/

namespace Doors.Real

/-- An isosceles right triangle with integer corners. The thesis lists three corner points; we list
the corner with the right angle first. -/
structure Triangle where
  /-- The corner with the right angle. -/
  apex : ℤ × ℤ
  /-- One end of the hypotenuse. -/
  p : ℤ × ℤ
  /-- The other end of the hypotenuse. -/
  q : ℤ × ℤ
  deriving DecidableEq, Repr, Inhabited

/-- An integer point in the real plane. -/
def toPlane (v : ℤ × ℤ) : Plane := (v.1, v.2)

/-- The triangle is non-degenerate, has its right angle at `apex`, and its catheti are equally
long. -/
def Triangle.Valid (t : Triangle) : Prop :=
  let u := t.p - t.apex
  let v := t.q - t.apex
  u ≠ 0 ∧ u.1 * v.1 + u.2 * v.2 = 0 ∧ u.1 ^ 2 + u.2 ^ 2 = v.1 ^ 2 + v.2 ^ 2

instance (t : Triangle) : Decidable t.Valid := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The closed triangle as a subset of the plane. -/
def Triangle.region (t : Triangle) : Set Plane :=
  convexHull ℝ {toPlane t.apex, toPlane t.p, toPlane t.q}

/-- Rotation of the plane by the angle `θ` around the point `m`. -/
noncomputable def rotate (m : Plane) (θ : ℝ) (v : Plane) : Plane :=
  (m.1 + (Real.cos θ * (v.1 - m.1) - Real.sin θ * (v.2 - m.2)),
   m.2 + (Real.sin θ * (v.1 - m.1) + Real.cos θ * (v.2 - m.2)))

/-- The middle point of the hypotenuse. -/
noncomputable def Triangle.center (t : Triangle) : Plane :=
  (2⁻¹ : ℝ) • (toPlane t.p + toPlane t.q)

/-- An instance of RealTriangularDoorPlacement: triangles that may be shifted, each with its
maximal shift to the right and up, and triangles that may be rotated. -/
structure Instance where
  /-- `T_s` together with the function `s`. -/
  shiftable : List (Triangle × (ℕ × ℕ))
  /-- `T_r`. -/
  rotatable : List Triangle
  deriving DecidableEq, Repr, Inhabited

/-- The area of a triangle after a shift. -/
def shifted (t : Triangle) (v : Plane) : Set Plane := (fun x => v + x) '' t.region

/-- The area of a triangle after a rotation around the middle point of its hypotenuse. -/
noncomputable def rotated (t : Triangle) (θ : ℝ) : Set Plane := rotate t.center θ '' t.region

/-- All triangles after applying the shifts `v` and the rotations `θ`. This is a family and not a
set, so two triangles that end up in the same place count as overlapping. -/
noncomputable def Instance.arrangement (I : Instance) (v : Fin I.shiftable.length → Plane)
    (θ : Fin I.rotatable.length → ℝ) :
    Fin I.shiftable.length ⊕ Fin I.rotatable.length → Set Plane
  | .inl i => shifted (I.shiftable.get i).1 (v i)
  | .inr j => rotated (I.rotatable.get j) (θ j)

/-- Every triangle of the instance is an isosceles right triangle. -/
def Instance.Valid (I : Instance) : Prop :=
  (∀ t ∈ I.shiftable, t.1.Valid) ∧ ∀ t ∈ I.rotatable, t.Valid

instance (I : Instance) : Decidable I.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-- **Definition 6.3**, RealTriangularDoorPlacement: some choice of allowed shifts and rotations
makes the interiors of all triangles pairwise disjoint. -/
def RealTriangularDoorPlacement : Set Instance :=
  {I | I.Valid ∧ ∃ (v : Fin I.shiftable.length → Plane) (θ : Fin I.rotatable.length → ℝ),
    (∀ i, 0 ≤ (v i).1 ∧ (v i).1 ≤ (I.shiftable.get i).2.1 ∧
      0 ≤ (v i).2 ∧ (v i).2 ≤ (I.shiftable.get i).2.2) ∧
    Pairwise fun x y => Disjoint (interior (I.arrangement v θ x)) (interior (I.arrangement v θ y))}

end Doors.Real
