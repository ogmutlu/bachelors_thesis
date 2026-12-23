import Doors.Open.Problems
import Doors.Motion.TileTable
import Doors.Motion.NP

/-!
# A floor on which closing doors helps an agent who only pulls

```
+---+---+---+
| T | b     |     The start is S and the target is T.
+=1=+=0=+   +     Door 0 opens into b, and door 1 into a. Door 2 opens into S.
| a | S |   |     Doors 1 and 2 swing onto the wall between a and S, from both sides.
+   +=2=+   +
|           |
+---+---+---+
```

The agent has to leave S through door 2, which then blocks door 1. With closing, the agent can return to S
through door 0 and pull door 2 shut.
-/

namespace Doors.Motion

open Side

/-- The floor. -/
def exFloor : Floor where
  doors := [mkDoor (1, 2) D L, mkDoor (0, 1) U R, mkDoor (1, 1) D L]
  walls := ((List.range 3).flatMap fun i => [⟨false, i, 0⟩, ⟨false, i, 3⟩, ⟨true, 0, i⟩, ⟨true, 3, i⟩]) ++
    [⟨true, 1, 1⟩, ⟨true, 1, 2⟩, ⟨true, 2, 1⟩]
  start := (1, 1)
  target := (0, 2)

/-- The states of the doors. -/
def exState (a b c : Bool) : Fin exFloor.doors.length → Bool := fun i => [a, b, c].getD i.val false

theorem occupies_iff {F : Floor} {z : Fin F.doors.length → Bool} {i : Fin F.doors.length} {b : Border} :
    F.DoorOccupies z i b ↔ if z i then (opening (F.doors.get i)).map Prod.snd = some b else (F.doors.get i).border = b := by
  unfold Floor.DoorOccupies
  split
  · constructor
    · rintro ⟨c, h⟩; rw [opening_iff.2 h]; rfl
    · intro h
      obtain ⟨⟨c, b'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      obtain rfl : b' = b := h2
      exact ⟨c, opening_iff.1 h1⟩
  · rfl

instance {F : Floor} {z : Fin F.doors.length → Bool} {i : Fin F.doors.length} {b : Border} : Decidable (F.DoorOccupies z i b) :=
  decidable_of_iff _ occupies_iff.symm

theorem exFloor_solvableOC : exFloor.SolvableOC {.pull} := by
  have w : ∀ {c c' : Cell} (b : Border) (x y z : Bool), (b, c') ∈ nbrs c → b ∉ exFloor.walls →
      (∀ i, ¬ exFloor.DoorOccupies (exState x y z) i b) →
        exFloor.StepOC {.pull} (c, exState x y z) (c', exState x y z) :=
    fun b x y z h1 h2 h3 => .step (.walk (mem_nbrs.1 h1) ⟨h2, h3⟩)
  have p : ∀ {c c' : Cell} (i : Fin 3) (b : Border) (x y z x' y' z' : Bool), exState x y z i = false →
      ((exFloor.doors.get i).border, c') ∈ nbrs c → opening (exFloor.doors.get i) = some (c, b) →
        (∀ j, ¬ exFloor.DoorOccupies (exState x y z) j b) →
          Function.update (exState x y z) i true = exState x' y' z' →
            exFloor.StepOC {.pull} (c, exState x y z) (c, exState x' y' z') :=
    fun i b x y z x' y' z' h1 h2 h3 h4 h5 => h5 ▸ .step (.pull rfl h1 (mem_nbrs.1 h2) (opening_iff.1 h3) h4)
  have e0 : (fun _ => false : Fin exFloor.doors.length → Bool) = exState false false false := by decide
  refine ⟨exState true true false, ?_⟩
  rw [e0]
  refine .head (p (c' := (1, 0)) 2 ⟨true, 1, 1⟩ _ _ _ false false true (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (1, 0)) ⟨false, 1, 1⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (2, 0)) ⟨true, 2, 0⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (2, 1)) ⟨false, 2, 1⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (2, 2)) ⟨false, 2, 2⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (1, 2)) ⟨true, 2, 2⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (p (c' := (1, 1)) 0 ⟨true, 1, 2⟩ _ _ _ true false true (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (1, 1)) ⟨false, 1, 2⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  have shut : exFloor.StepOC {.pull} ((1, 1), exState true false true) ((1, 1), exState true false false) := by
    have e : Function.update (exState true false true) (2 : Fin 3) false = exState true false false := by decide
    have h : ∀ j : Fin exFloor.doors.length, j.val = 2 ∨ ¬ exFloor.DoorOccupies (exState true false true) j ⟨false, 1, 1⟩ := by decide
    exact e ▸ Floor.StepOC.pullShut (F := exFloor) (i := (2 : Fin 3)) (b := ⟨true, 1, 1⟩) rfl (by decide) (opening_iff.1 (by decide))
      fun j hj => (h j).resolve_left fun e => hj (Fin.ext e)
  refine .head shut ?_
  refine .head (w (c' := (1, 2)) ⟨false, 1, 2⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (2, 2)) ⟨true, 2, 2⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (2, 1)) ⟨false, 2, 2⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (2, 0)) ⟨false, 2, 1⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (1, 0)) ⟨true, 2, 0⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (0, 0)) ⟨true, 1, 0⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (w (c' := (0, 1)) ⟨false, 0, 1⟩ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine .head (p (c' := (0, 2)) 1 ⟨true, 1, 1⟩ _ _ _ true true false (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  exact .single (w (c' := (0, 2)) ⟨false, 0, 2⟩ _ _ _ (by decide) (by decide) (by decide))

theorem exFloor_validOC : exFloor.ValidOC := by
  refine ⟨⟨enclosed_iff.2 ⟨((0, 0), (3, 3)), ?_⟩, by decide⟩, by decide⟩
  exact boxT_iff.1 (by decide)

/-- Without closing, door 1 stays closed: the agent leaves the start only by opening door 2. -/
theorem exFloor_not_solvable : ¬ exFloor.Solvable {.pull} := by
  intro h
  obtain ⟨O, h⟩ := lsteps_of_solvable exFloor_validOC.1.2 h
  have key : ∀ x, Relation.ReflTransGen (LStep (· ∈ exFloor.walls) exFloor.doors {.pull}) (exFloor.start, []) x →
      mkDoor (0, 1) U R ∉ x.2 ∧ x.1 ≠ (0, 2) ∧ (mkDoor (1, 1) D L ∉ x.2 → x.1 = (1, 1) ∧ mkDoor (1, 2) D L ∉ x.2) := by
    intro x hx
    induction hx with
    | refl => simp [exFloor]
    | tail _ hs ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      cases hs with
      | @walk c c' O b hb hw ho =>
        have o1 : b ≠ ⟨false, 0, 2⟩ := fun e => ho ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .inr ⟨h1, e ▸ rfl⟩⟩
        refine ⟨h1, ?_, fun h4 => ?_⟩
        · rintro rfl
          have hn := mem_nbrs.2 hb.symm
          simp [nbrs] at hn
          rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hw (by decide)
          · exact hw (by decide)
          · exact o1 rfl
        · exfalso
          obtain ⟨rfl, h5⟩ := h3 h4
          have hn := mem_nbrs.2 hb
          simp [nbrs] at hn
          rcases hn with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hw (by decide)
          · exact ho ⟨_, List.mem_cons_self, .inr ⟨h5, rfl⟩⟩
          · exact hw (by decide)
          · exact ho ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), .inr ⟨h4, rfl⟩⟩
      | @open_ c c' e O d b hd hO hb hop ho hm =>
        obtain ⟨rfl, -⟩ : e = c ∧ _ := hm.resolve_left (by simp)
        have hop' := opening_iff.2 hop
        simp only [exFloor, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · -- door 0 opens into the upper cell
          obtain ⟨rfl, rfl⟩ : ((1, 2) : Cell) = e ∧ (⟨true, 1, 2⟩ : Border) = b := by simpa [opening, mkDoor, borderAt] using hop'
          have h4 : mkDoor (1, 1) D L ∈ O := by
            by_contra h4
            exact absurd (h3 h4).1 (by simp)
          exact ⟨by simp only [List.mem_cons, not_or]; exact ⟨by decide, h1⟩, h2, fun h => absurd (List.mem_cons_of_mem _ h4) h⟩
        · -- door 1 is blocked by door 2
          obtain ⟨rfl, rfl⟩ : ((0, 1) : Cell) = e ∧ (⟨true, 1, 1⟩ : Border) = b := by simpa [opening, mkDoor, borderAt] using hop'
          have h4 : mkDoor (1, 1) D L ∈ O := by
            by_contra h4
            exact absurd (h3 h4).1 (by simp)
          exact absurd ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), .inl ⟨h4, (1, 1), opening_iff.1 (by decide)⟩⟩ ho
        · exact ⟨by simp only [List.mem_cons, not_or]; exact ⟨by decide, h1⟩, h2, fun h => absurd List.mem_cons_self h⟩
  exact (key _ h).2.1 rfl

end Doors.Motion
