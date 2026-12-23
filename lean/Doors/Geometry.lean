import Mathlib

/-!
# Doors as regions of the plane (thesis, Chapter 2)

A threshold is a grid segment. A door on it is determined by the side it opens to and by the end
of the threshold that carries the hinge. The thesis writes such an orientation as a pair of
compass directions `(o, f) ∈ O × O`; since `O × O` also contains pairs that make no sense for a
given threshold (a horizontal door opening leftwards), we use the four meaningful choices and
translate them to compass directions in `Threshold.openingDir` and `Threshold.fixedDir`.

Door regions are **closed** sets, and two doors interfere as soon as they touch. The clause gadget
of the thesis (Figure 3.7) depends on this.
-/

namespace Doors

/-- The real plane. Only its vector space structure and squared lengths written out in
coordinates are used, so the choice of norm does not matter. -/
abbrev Plane := ℝ × ℝ

/-- A grid point `ℕ₀²`, seen in the real plane. -/
def toPlane (p : ℕ × ℕ) : Plane := (p.1, p.2)

/-- A door threshold: the segment between two grid points. -/
structure Threshold where
  /-- First endpoint. -/
  a : ℕ × ℕ
  /-- Second endpoint. -/
  b : ℕ × ℕ
  deriving DecidableEq, Repr, Inhabited

/-- How a door sits on its threshold. -/
structure Orientation where
  /-- `true` if the door opens to the left-hand side when walking from `a` to `b`. -/
  side : Bool
  /-- `false` if the hinge is at `a`, `true` if it is at `b`. -/
  hinge : Bool
  deriving DecidableEq, Repr, Inhabited, Fintype

/-- The three door shapes of Figure 2.1. -/
inductive Shape
  | circular
  | squared
  | triangular
  deriving DecidableEq, Repr

/-- The opening range in door coordinates: the first coordinate runs along the threshold, away
from the hinge, and the second one runs in the opening direction. The door has length one. -/
def Shape.base : Shape → Set Plane
  | .circular => {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ 1}
  | .squared => {q | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}
  | .triangular => {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

namespace Threshold

/-- The end of the threshold that carries the hinge. -/
def hingePoint (d : Threshold) (o : Orientation) : Plane :=
  if o.hinge then toPlane d.b else toPlane d.a

/-- The vector from the hinge to the other end of the threshold. -/
def along (d : Threshold) (o : Orientation) : Plane :=
  if o.hinge then toPlane d.a - toPlane d.b else toPlane d.b - toPlane d.a

/-- The vector perpendicular to the threshold, of the same length, in the opening direction. -/
def across (d : Threshold) (o : Orientation) : Plane :=
  let v := toPlane d.b - toPlane d.a
  if o.side then (-v.2, v.1) else (v.2, -v.1)

end Threshold

/-- The closed area that a door of the given shape can occupy. -/
def doorRegion (S : Shape) (d : Threshold) (o : Orientation) : Set Plane :=
  (fun q : Plane => d.hingePoint o + q.1 • d.along o + q.2 • d.across o) '' S.base

/-- Two doors interfere if their closed areas intersect. -/
def Interferes (S : Shape) (d : Threshold) (o : Orientation) (d' : Threshold) (o' : Orientation) :
    Prop :=
  (doorRegion S d o ∩ doorRegion S d' o').Nonempty

theorem interferes_comm {S : Shape} {d d' : Threshold} {o o' : Orientation} :
    Interferes S d o d' o' ↔ Interferes S d' o' d o := by
  rw [Interferes, Set.inter_comm, Interferes]

/-- A squared door occupies the same area whichever end carries the hinge, so only its side
matters. This is why the thesis drops the fixed side for squared doors. -/
theorem doorRegion_squared_hinge (d : Threshold) (s h h' : Bool) :
    doorRegion .squared d ⟨s, h⟩ = doorRegion .squared d ⟨s, h'⟩ := by
  suffices H : ∀ h h' : Bool, doorRegion .squared d ⟨s, h⟩ ⊆ doorRegion .squared d ⟨s, h'⟩ from
    (H h h').antisymm (H h' h)
  rintro h h' _ ⟨⟨x, y⟩, ⟨hx0, hx1, hy0, hy1⟩, rfl⟩
  by_cases hh : h = h'
  · subst hh
    exact ⟨(x, y), ⟨hx0, hx1, hy0, hy1⟩, rfl⟩
  · refine ⟨(1 - x, y), ⟨by simpa using hx1, by simpa using hx0, hy0, hy1⟩, ?_⟩
    cases h <;> cases h' <;> simp_all [Threshold.hingePoint, Threshold.along, Threshold.across,
      Prod.ext_iff] <;> constructor <;> ring

/-- Two doors on the same threshold always interfere, for every shape. -/
theorem interferes_self (S : Shape) (d : Threshold) (o o' : Orientation) :
    Interferes S d o d o' := by
  have key : ∀ (o : Orientation) (h : Bool), (if h then toPlane d.b else toPlane d.a) ∈
      doorRegion S d o := by
    rintro ⟨s, h₀⟩ h
    by_cases hh : h = h₀
    · refine ⟨(0, 0), by cases S <;> simp [Shape.base], ?_⟩
      subst hh; simp [Threshold.hingePoint]
    · refine ⟨(1, 0), by cases S <;> simp [Shape.base], ?_⟩
      cases h <;> cases h₀ <;> simp_all [Threshold.hingePoint, Threshold.along]
  exact ⟨toPlane d.a, by simpa using key o false, by simpa using key o' false⟩

/-! ### Compass directions -/

/-- The set `O` of the thesis. -/
inductive Dir
  | left | right | up | down
  deriving DecidableEq, Repr

namespace Threshold

/-- The compass name of the opening side: up or down for horizontal thresholds, and left or right
otherwise. -/
def openingDir (d : Threshold) (o : Orientation) : Dir :=
  if d.a.2 = d.b.2 then (if o.side = decide (d.a.1 < d.b.1) then .up else .down)
  else (if o.side = decide (d.b.2 < d.a.2) then .right else .left)

/-- The compass name of the hinge side: up or down for vertical thresholds, and left or right
otherwise. -/
def fixedDir (d : Threshold) (o : Orientation) : Dir :=
  if d.a.1 = d.b.1 then (if o.hinge = decide (d.a.2 < d.b.2) then .up else .down)
  else (if o.hinge = decide (d.a.1 < d.b.1) then .right else .left)

/-- The thesis's pair `(o, f)` determines our orientation, so nothing is lost. -/
theorem dir_injective (d : Threshold) :
    Function.Injective fun o => (d.openingDir o, d.fixedDir o) := by
  rintro ⟨s, h⟩ ⟨s', h'⟩ H
  simp only [Prod.mk.injEq, openingDir, fixedDir] at H
  obtain ⟨H₁, H₂⟩ := H
  have hs : s = s' := by
    revert H₁
    generalize decide (d.a.1 < d.b.1) = u
    generalize decide (d.b.2 < d.a.2) = v
    split <;> cases s <;> cases s' <;> cases u <;> cases v <;> simp
  have hh : h = h' := by
    revert H₂
    generalize decide (d.a.2 < d.b.2) = u
    generalize decide (d.a.1 < d.b.1) = v
    split <;> cases h <;> cases h' <;> cases u <;> cases v <;> simp
  rw [hs, hh]

/-- For non-horizontal thresholds, "opening rightwards" means that the opening direction has a
positive `x`-coordinate, as in Figure 2.2. -/
theorem openingDir_eq_right_iff (d : Threshold) (o : Orientation) (h : d.a.2 ≠ d.b.2) :
    d.openingDir o = .right ↔ 0 < (d.across o).1 := by
  have h' : (d.a.2 : ℝ) ≠ d.b.2 := by exact_mod_cast h
  rcases o with ⟨_ | _, _⟩ <;> rcases lt_or_gt_of_ne h with hl | hl <;>
    simp [openingDir, across, toPlane, h, hl, not_lt.mpr hl.le]

/-- For horizontal thresholds, "opening upwards" means that the opening direction points up. -/
theorem openingDir_eq_up_iff (d : Threshold) (o : Orientation) (h : d.a.2 = d.b.2)
    (hne : d.a ≠ d.b) : d.openingDir o = .up ↔ 0 < (d.across o).2 := by
  have hx : d.a.1 ≠ d.b.1 := fun hx => hne (Prod.ext hx h)
  rcases o with ⟨_ | _, _⟩ <;> rcases lt_or_gt_of_ne hx with hl | hl <;>
    simp [openingDir, across, toPlane, h, hl, not_lt.mpr hl.le]

end Threshold

end Doors
