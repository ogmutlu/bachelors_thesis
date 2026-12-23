import Doors.Open.PullP
import Doors.Open.PSpace
import Doors.Open.Closing
import Doors.Open.Example
import Doors.Motion.SatReduction
import CslibFrontier.Computability.Complexity.Classes.NP.Closure

/-!
# Answers to open questions of the thesis

The introduction and Section 5.2 of the thesis leave open whether Pull-Open-Doors is NP-hard, and what the
complexity of the variants with closing is. This file collects the answers that are proved in Lean.

The rule for closing doors is not fixed in the thesis. The results about closing hold for the rule in
`Doors.Open.Problems`, which is the mirror image of the rule for opening.
-/

namespace Doors.Motion

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Pull-Open-Doors -/

/-- **Pull-Open-Doors is NP-complete** for arbitrary placements, as in Definition 5.1. -/
theorem pullOpenDoors_npComplete : NPComplete encFloor PullOpenDoors := ⟨pullOpenDoors_mem, pullOpenDoors_hard⟩

/-- **Pull-Open-Doors is in P for legal placements** of squared doors. This contrasts with Remark 5.10. -/
theorem pullOpenDoors_squared_mem_P : {F : Floor | F ∈ PullOpenDoors ∧ F.Legal .squared} ∈ P encFloor := pull_squared_mem_P

/-- **Pull-Open-Doors is in P for legal placements** of circular doors. -/
theorem pullOpenDoors_circular_mem_P : {F : Floor | F ∈ PullOpenDoors ∧ F.Legal .circular} ∈ P encFloor := pull_circular_mem_P

/-! ### Closing doors -/

/-- **Closing doors does not help an agent who only pushes**, as the thesis suspects. -/
theorem push_closing_useless {F : Floor} (h : F.ValidOC) : F.SolvableOC {.push} ↔ F.Solvable {.push} :=
  solvableOC_iff (by simp) (by simp) h.1.2 h.2

/-- Closing doors does not help an agent who only pulls, if the placement is legal. -/
theorem pull_closing_useless {F : Floor} (h : F.ValidOC) {S : Shape} (hL : F.Legal S) :
    F.SolvableOC {.pull} ↔ F.Solvable {.pull} :=
  solvableOC_iff (by simp) (fun _ => hL.apart) h.1.2 h.2

/-- For arbitrary placements, closing doors can help an agent who only pulls. -/
theorem pull_closing_helps : ∃ F : Floor, F.ValidOC ∧ F.SolvableOC {.pull} ∧ ¬ F.Solvable {.pull} :=
  ⟨exFloor, exFloor_validOC, exFloor_solvableOC, exFloor_not_solvable⟩

/-- The floors without thresholds on walls. -/
theorem noWall_mem_P : {F : Floor | ∀ d ∈ F.doors, d.border ∉ F.walls} ∈ P encFloor := by
  have m : ComputableInPolyTime (fun x : Floor × Door => decide (x.2.border ∈ x.1.walls)) (encProd encFloor encDoor) encBool :=
    .decide_mem (computable_walls.comp (.fst _ _)) (computable_border.comp (.snd _ _))
  have t : ComputableInPolyTime (fun x : Floor × Door => !decide (x.2.border ∈ x.1.walls)) (encProd encFloor encDoor) encBool :=
    computable_not.comp m
  have a : ComputableInPolyTime (fun F : Floor => F.doors.all fun d => !decide (d.border ∈ F.walls)) encFloor encBool :=
    ComputableInPolyTime.allWith t .id' computable_doors
  exact mem_P.2 ⟨_, a, fun F => by simp⟩

/-- The floors of the reductions have no threshold on a wall. -/
theorem gridFloor_noWall {md : Mode} {W H : ℕ} {K : Pos → Kind} {s g : Pos} (hu : ∀ T, K T ∈ usedKinds) :
    ∀ d ∈ (gridFloor md W H K s g).doors, d.border ∉ (gridFloor md W H K s g).walls := by
  intro d hd hw
  obtain ⟨T, -, l, hl, rfl⟩ := mem_doors.1 hd
  obtain ⟨T', -, b, hb, e⟩ := mem_walls.1 hw
  obtain ⟨h1, h2, -⟩ := Kind.mem_walls.1 hb
  obtain ⟨rfl, rfl⟩ := shiftBorder_inj (door_facts hu hl).1 h1 e
  exact h2.2 l hl rfl

theorem satFloor_validOC (md : Mode) (φ : Cslib.Logic.PL.CNF ℕ) : (satFloor md φ).ValidOC :=
  ⟨satFloor_valid md φ, gridFloor_noWall (satLayout (width_pos φ) _).used⟩

theorem pushOpenClose_eq : PushOpenCloseDoors = PushOpenDoors ∩ {F : Floor | ∀ d ∈ F.doors, d.border ∉ F.walls} := by
  ext F
  exact ⟨fun h => ⟨⟨h.1.1, (push_closing_useless h.1).1 h.2⟩, h.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2⟩, (push_closing_useless ⟨h.1.1, h.2⟩).2 h.1.2⟩⟩

/-- **Push-Open/Close-Doors is NP-complete**, as the thesis suspects. -/
theorem pushOpenCloseDoors_npComplete : NPComplete encFloor PushOpenCloseDoors := by
  constructor
  · rw [pushOpenClose_eq]
    exact inter_mem_NP pushOpenDoors_mem (P_subset_NP noWall_mem_P)
  · exact (CookLevin.SAT_npHard).trans ⟨satFloor .push, computable_satFloor .push, fun φ =>
      ⟨fun h => ⟨satFloor_validOC _ _, (push_closing_useless (satFloor_validOC _ _)).2 ((satFloor_iff .push φ).2 h)⟩,
        fun h => (satFloor_iff .push φ).1 ((push_closing_useless h.1).1 h.2)⟩⟩

theorem pullOpenClose_eq (S : Shape) : {F : Floor | F ∈ PullOpenCloseDoors ∧ F.Legal S} =
    {F : Floor | F ∈ PullOpenDoors ∧ F.Legal S} ∩ {F : Floor | ∀ d ∈ F.doors, d.border ∉ F.walls} := by
  ext F
  exact ⟨fun h => ⟨⟨⟨h.1.1.1, (pull_closing_useless h.1.1 h.2).1 h.1.2⟩, h.2⟩, h.1.1.2⟩,
    fun h => ⟨⟨⟨h.1.1.1, h.2⟩, (pull_closing_useless ⟨h.1.1.1, h.2⟩ h.1.2).2 h.1.1.2⟩, h.1.2⟩⟩

/-- **Pull-Open/Close-Doors is in P for legal placements** of squared doors. -/
theorem pullOpenCloseDoors_squared_mem_P : {F : Floor | F ∈ PullOpenCloseDoors ∧ F.Legal .squared} ∈ P encFloor := by
  rw [pullOpenClose_eq]; exact inter_mem_P pull_squared_mem_P noWall_mem_P

/-- **Pull-Open/Close-Doors is in P for legal placements** of circular doors. -/
theorem pullOpenCloseDoors_circular_mem_P : {F : Floor | F ∈ PullOpenCloseDoors ∧ F.Legal .circular} ∈ P encFloor := by
  rw [pullOpenClose_eq]; exact inter_mem_P pull_circular_mem_P noWall_mem_P

/-! ### Closing doors: membership in PSPACE (the upper bounds of the introduction) -/

/-- Push-Open/Close-Doors is in PSPACE. -/
theorem pushOpenCloseDoors_mem_PSPACE' : PushOpenCloseDoors ∈ PSPACE encFloor := pushOpenCloseDoors_mem_PSPACE

/-- Pull-Open/Close-Doors is in PSPACE. -/
theorem pullOpenCloseDoors_mem_PSPACE' : PullOpenCloseDoors ∈ PSPACE encFloor := pullOpenCloseDoors_mem_PSPACE

/-- Push/Pull-Open/Close-Doors is in PSPACE. -/
theorem pushPullOpenCloseDoors_mem_PSPACE' : PushPullOpenCloseDoors ∈ PSPACE encFloor := pushPullOpenCloseDoors_mem_PSPACE

/-- The same problems, when the input also says which doors are open at first, are in PSPACE. -/
theorem openCloseDoorsFrom_mem_PSPACE : PushOpenCloseDoorsFrom ∈ PSPACE encFloorFrom ∧
    PullOpenCloseDoorsFrom ∈ PSPACE encFloorFrom ∧ PushPullOpenCloseDoorsFrom ∈ PSPACE encFloorFrom :=
  ⟨pushOpenCloseDoorsFrom_mem_PSPACE, pullOpenCloseDoorsFrom_mem_PSPACE, pushPullOpenCloseDoorsFrom_mem_PSPACE⟩

end Doors.Motion
