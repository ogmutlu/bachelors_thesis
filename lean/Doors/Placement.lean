import Doors.Geometry

/-!
# Placements, moves and reachability (thesis, Chapters 2, 3 and 4)

A set of thresholds is given as a duplicate-free list, and a placement assigns an orientation to
each position of the list.
-/

namespace Doors

/-- `D` describes a finite set of thresholds: every entry is a proper segment and no entry is
repeated. -/
def ValidThresholds (D : List Threshold) : Prop :=
  (∀ d ∈ D, d.a ≠ d.b) ∧ D.Nodup

instance (D : List Threshold) : Decidable (ValidThresholds D) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A placement: one orientation per threshold. -/
abbrev Placement (D : List Threshold) := Fin D.length → Orientation

/-- A placement is legal if no two different doors interfere. -/
def Legal (S : Shape) (D : List Threshold) (p : Placement D) : Prop :=
  ∀ i j, i ≠ j → ¬ Interferes S (D.get i) (p i) (D.get j) (p j)

/-- The placement of squared doors that opens each door to the given side. The hinge does not
matter by `doorRegion_squared_hinge`. -/
def sidePlacement {D : List Threshold} (s : Fin D.length → Bool) : Placement D :=
  fun i => ⟨s i, false⟩

/-! ### Reconfiguration -/

section Moves

variable {ι α : Type*}

/-- A move changes the value at exactly one position and must end in a legal state. -/
def Move (legal : (ι → α) → Prop) (p q : ι → α) : Prop :=
  legal q ∧ ∃ i, p i ≠ q i ∧ ∀ j, j ≠ i → p j = q j

/-- `q` can be reached from `p` by a finite sequence of moves through legal states. -/
def Reaches (legal : (ι → α) → Prop) : (ι → α) → (ι → α) → Prop :=
  Relation.ReflTransGen (Move legal)

theorem Reaches.legal {legal : (ι → α) → Prop} {p q : ι → α} (h : Reaches legal p q)
    (hp : legal p) : legal q := by
  induction h with
  | refl => exact hp
  | tail _ h _ => exact h.1

theorem Move.symm {legal : (ι → α) → Prop} {p q : ι → α} (hp : legal p) (h : Move legal p q) :
    Move legal q p :=
  let ⟨_, i, hi, hj⟩ := h
  ⟨hp, i, hi.symm, fun j hij => (hj j hij).symm⟩

/-- Moves can be undone, so reachability between legal states is symmetric. -/
theorem Reaches.symm {legal : (ι → α) → Prop} {p q : ι → α} (hp : legal p)
    (h : Reaches legal p q) : Reaches legal q p := by
  induction h with
  | refl => exact .refl
  | tail h₁ h₂ ih => exact .head (h₂.symm (Reaches.legal h₁ hp)) ih

end Moves

end Doors
