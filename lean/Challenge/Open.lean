import Doors.Hypotheses
import Doors.Open.Problems
import Doors.Open.Initial

/-!
# Challenge: open questions

Only statements, with `sorry` instead of proofs. This file imports the definitions of the problems and
none of the proofs. `lake comparator --config Challenge/chapterOpen.json` checks that `Doors.Open.Statements`
proves exactly these statements.
-/

namespace Doors

open Cslib.Complexity Turing.MultiTapeTM

namespace Motion

/-- Pull-Open-Doors is NP-complete. -/
theorem pullOpenDoors_npComplete : NPComplete encFloor PullOpenDoors := by
  sorry

/-- Pull-Open-Doors is in P for legal placements of squared doors. -/
theorem pullOpenDoors_squared_mem_P : {F : Floor | F ∈ PullOpenDoors ∧ F.Legal .squared} ∈ P encFloor := by
  sorry

/-- Pull-Open-Doors is in P for legal placements of circular doors. -/
theorem pullOpenDoors_circular_mem_P : {F : Floor | F ∈ PullOpenDoors ∧ F.Legal .circular} ∈ P encFloor := by
  sorry

/-- Closing doors does not help an agent who only pushes. -/
theorem push_closing_useless {F : Floor} (h : F.ValidOC) : F.SolvableOC {.push} ↔ F.Solvable {.push} := by
  sorry

/-- Closing doors does not help an agent who only pulls, if the placement is legal. -/
theorem pull_closing_useless {F : Floor} (h : F.ValidOC) {S : Shape} (hL : F.Legal S) :
    F.SolvableOC {.pull} ↔ F.Solvable {.pull} := by
  sorry

/-- For arbitrary placements, closing doors can help an agent who only pulls. -/
theorem pull_closing_helps : ∃ F : Floor, F.ValidOC ∧ F.SolvableOC {.pull} ∧ ¬ F.Solvable {.pull} := by
  sorry

/-- Push-Open/Close-Doors is NP-complete. -/
theorem pushOpenCloseDoors_npComplete : NPComplete encFloor PushOpenCloseDoors := by
  sorry

/-- Pull-Open/Close-Doors is in P for legal placements of squared doors. -/
theorem pullOpenCloseDoors_squared_mem_P : {F : Floor | F ∈ PullOpenCloseDoors ∧ F.Legal .squared} ∈ P encFloor := by
  sorry

/-- Pull-Open/Close-Doors is in P for legal placements of circular doors. -/
theorem pullOpenCloseDoors_circular_mem_P : {F : Floor | F ∈ PullOpenCloseDoors ∧ F.Legal .circular} ∈ P encFloor := by
  sorry

/-- Push-Open/Close-Doors is in PSPACE. -/
theorem pushOpenCloseDoors_mem_PSPACE' : PushOpenCloseDoors ∈ PSPACE encFloor := by
  sorry

/-- Pull-Open/Close-Doors is in PSPACE. -/
theorem pullOpenCloseDoors_mem_PSPACE' : PullOpenCloseDoors ∈ PSPACE encFloor := by
  sorry

/-- Push/Pull-Open/Close-Doors is in PSPACE. -/
theorem pushPullOpenCloseDoors_mem_PSPACE' : PushPullOpenCloseDoors ∈ PSPACE encFloor := by
  sorry

/-- The same problems, when the input also says which doors are open at first, are in PSPACE. -/
theorem openCloseDoorsFrom_mem_PSPACE : PushOpenCloseDoorsFrom ∈ PSPACE encFloorFrom ∧
    PullOpenCloseDoorsFrom ∈ PSPACE encFloorFrom ∧ PushPullOpenCloseDoorsFrom ∈ PSPACE encFloorFrom := by
  sorry

end Motion

end Doors
