import Doors.Tiles.Table

/-!
# The gadgets of Chapter 3 as drawn in the thesis

These are the doors of Figures 3.5 to 3.8 at the positions given there, all of length 2. They are not
used by the proof of Theorem 3.5: its tiles contain the transport and clause gadgets, but a different
split gadget, because the one of Figure 3.6 does not fit into a tile in all the positions needed.
-/

namespace Doors.Gadgets

open Doors.Tiles

/-- There is a legal placement in which the doors with a given side open to this side. -/
def Achievable (D : List (Ax × Option Bool)) : Prop :=
  ∃ o, LegalOn 2 (D.map Prod.fst) o ∧ ∀ e ∈ D, ∀ b, e.2 = some b → (o e.1).side = b

/-- The orientations that open to the given side. -/
def withSide : Option Bool → List Orientation
  | some b => [⟨b, false⟩, ⟨b, true⟩]
  | none => [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]

theorem mem_withSide {b : Option Bool} {o : Orientation} :
    o ∈ withSide b ↔ ∀ c, b = some c → o.side = c := by
  obtain ⟨s, h⟩ := o
  rcases b with _ | b
  · cases s <;> cases h <;> simp [withSide]
  · cases s <;> cases h <;> cases b <;> simp [withSide]

theorem achievable_iff {D : List (Ax × Option Bool)} (hD : (D.map Prod.fst).Nodup) :
    Achievable D ↔ search 2 (D.map fun e => (e.1, withSide e.2)) [] = true := by
  have h1 : (D.map fun e => (e.1, withSide e.2)).map Prod.fst = D.map Prod.fst := by simp
  rw [search_iff (h1 ▸ hD)]
  refine exists_congr fun w => ?_
  have h2 : (D.map fun e => (e.1, withSide e.2)).Pairwise
      (fun e e' => e.1.conflict 2 (w e.1) e'.1 (w e'.1) = false) ↔ LegalOn 2 (D.map Prod.fst) w := by
    rw [List.pairwise_map]
    have e : (D.map Prod.fst).Pairwise (fun d d' : Ax => d.conflict 2 (w d) d' (w d') = false) ↔ _ :=
      List.pairwise_map
    rw [← e]
    constructor
    · intro h d hd e he hde
      have : Std.Symm (fun d d' : Ax => d.conflict 2 (w d) d' (w d') = false) :=
        ⟨fun _ _ h => by rwa [Ax.conflict_comm (by decide)]⟩
      exact h.forall hd he hde
    · intro h
      exact hD.imp_of_mem fun hd he hde => h _ hd _ he hde
  rw [h2]
  simp only [List.forall_mem_map, mem_withSide, List.not_mem_nil, false_imp_iff, implies_true,
    true_and]
  exact and_comm

/-- **Transport gadget** (Figure 3.5) and clause gadget for two literals (Figure 3.8): two parallel
doors at distance 3 cannot open towards each other, and every other choice of sides is possible. -/
theorem transport (left right : Bool) :
    Achievable [(⟨true, 0, 0⟩, some left), (⟨true, 3, 0⟩, some right)] ↔
      ¬ (left = false ∧ right = true) := by
  rw [achievable_iff (by simp)]
  revert left right; decide +kernel

/-- **Split gadget** (Figure 3.6), moved one unit to the right. If the lower door opens upwards, then
both output doors open away from the gadget; if it opens downwards, they can open to any side. -/
theorem split (input up right : Bool) :
    Achievable [(⟨false, 1, 0⟩, some input), (⟨false, 1, 3⟩, none), (⟨false, 0, 5⟩, some up),
      (⟨true, 4, 4⟩, none), (⟨true, 7, 4⟩, some right)] ↔
        (input = true → up = true ∧ right = false) := by
  rw [achievable_iff (by simp)]
  revert input up right; decide +kernel

/-- **Clause gadget** (Figure 3.7): the three doors cannot all open into the gadget, and every other
choice of sides is possible. -/
theorem clause (left right bottom : Bool) :
    Achievable [(⟨true, 0, 0⟩, some left), (⟨true, 6, 0⟩, some right), (⟨false, 2, 0⟩, some bottom)] ↔
      ¬ (left = false ∧ right = true ∧ bottom = true) := by
  rw [achievable_iff (by simp)]
  revert left right bottom; decide +kernel

end Doors.Gadgets
