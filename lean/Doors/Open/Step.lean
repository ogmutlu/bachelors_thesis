import Doors.Open.Problems
import Doors.Open.PullP

/-!
# One action with closing, as a test

States are written with a list of bits for the doors. `stepB` tests whether one action of the agent,
who may also close doors, leads from one state to another.
-/

namespace Doors.Motion

/-- A state, with one bit for each door. -/
abbrev St := Cell × List Bool

/-- The bits as a function on the doors. -/
def bitsOf (F : Floor) (zs : List Bool) : Fin F.doors.length → Bool := fun i => zs.getD i false

/-- Door `d` in the state `o` occupies `b`. -/
def occOne (x : (Door × Bool) × Border) : Bool :=
  if x.1.2 then (openings x.1.1).any fun e => decide (e.2 = x.2) else decide (x.1.1.border = x.2)

/-- A door other than number `k` occupies `b`. -/
def occBy (x : ((List Door × List Bool) × ℕ) × Border) : Bool :=
  (List.range x.1.1.1.length).any fun j => !decide (j = x.1.2) &&
    occOne ((x.1.1.1.getD j default, x.1.1.2.getD j false), x.2)

/-- The agent walks. -/
def walkB (x : Floor × (St × St)) : Bool :=
  decide (x.2.2.2 = x.2.1.2) && (nbrs x.2.1.1).any fun y => decide (y.2 = x.2.2.1) &&
    (!decide (y.1 ∈ x.1.walls) && !occBy (((x.1.doors, x.2.1.2), x.1.doors.length), y.1))

/-- The agent opens door number `k`. -/
def openB (p : Bool × Bool) (x : (Floor × (St × St)) × ℕ) : Bool :=
  (!(x.1.2.1.2.getD x.2 false) && decide (x.1.2.2.2 = x.1.2.1.2.set x.2 true)) &&
    (nbrs x.1.2.1.1).any fun y => decide (y.1 = (x.1.1.doors.getD x.2 default).border) &&
      (openings (x.1.1.doors.getD x.2 default)).any fun o =>
        !occBy (((x.1.1.doors, x.1.2.1.2), x.1.1.doors.length), o.2) &&
          ((decide (o.1 = y.2) && p.1) || (decide (o.1 = x.1.2.1.1) && p.2))

/-- The agent closes door number `k`. -/
def shutB (p : Bool × Bool) (x : (Floor × (St × St)) × ℕ) : Bool :=
  (x.1.2.1.2.getD x.2 false && decide (x.1.2.2.2 = x.1.2.1.2.set x.2 false)) &&
    (!occBy (((x.1.1.doors, x.1.2.1.2), x.2), (x.1.1.doors.getD x.2 default).border) &&
      (openings (x.1.1.doors.getD x.2 default)).any fun o =>
        (p.1 && (!decide (o.2 ∈ x.1.1.walls) && (nbrs x.1.2.1.1).any fun y => decide (y.1 = o.2) && decide (y.2 = o.1))) ||
          (p.2 && decide (o.1 = x.1.2.1.1)))

/-- **One action**, with closing. -/
def stepB (p : Bool × Bool) (x : Floor × (St × St)) : Bool :=
  walkB x || (decide (x.2.2.1 = x.2.1.1) && (List.range x.1.doors.length).any fun k => openB p (x, k) || shutB p (x, k))

/-! ### Correctness -/

section

variable {F : Floor}

theorem occOne_iff {d : Door} {o : Bool} {b : Border} :
    occOne ((d, o), b) = true ↔ if o then ∃ c, OpensInto d c b else d.border = b := by
  cases o
  · simp [occOne]
  · simp only [occOne, ite_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, h, rfl⟩; exact ⟨_, mem_openings.1 h⟩
    · rintro ⟨c, h⟩; exact ⟨(c, b), mem_openings.2 h, rfl⟩

theorem get_eq_getD (i : Fin F.doors.length) : F.doors.get i = F.doors.getD i default := by
  rw [List.getD_eq_getElem _ _ i.2]; rfl

theorem occBy_iff {zs : List Bool} {k : ℕ} {b : Border} :
    occBy (((F.doors, zs), k), b) = true ↔ ∃ i : Fin F.doors.length, (i : ℕ) ≠ k ∧ F.DoorOccupies (bitsOf F zs) i b := by
  simp only [occBy, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    occOne_iff, Floor.DoorOccupies, bitsOf, get_eq_getD]
  exact ⟨fun ⟨j, hj, h1, h2⟩ => ⟨⟨j, hj⟩, h1, h2⟩, fun ⟨i, h1, h2⟩ => ⟨i, i.2, h1, h2⟩⟩

theorem not_occBy_iff {zs : List Bool} {b : Border} :
    occBy (((F.doors, zs), F.doors.length), b) = false ↔ ∀ i, ¬ F.DoorOccupies (bitsOf F zs) i b := by
  rw [← Bool.not_eq_true, occBy_iff]
  simp only [not_exists, not_and]
  exact ⟨fun h i => h i (Nat.ne_of_lt i.2), fun h i _ => h i⟩

theorem not_occBy_iff' {zs : List Bool} (i : Fin F.doors.length) {b : Border} :
    occBy (((F.doors, zs), (i : ℕ)), b) = false ↔ ∀ j, j ≠ i → ¬ F.DoorOccupies (bitsOf F zs) j b := by
  rw [← Bool.not_eq_true, occBy_iff]
  simp only [not_exists, not_and]
  exact ⟨fun h j hj => h j fun e => hj (Fin.ext e), fun h j hj => h j fun e => hj (congrArg Fin.val e)⟩

theorem bitsOf_inj {zs zs' : List Bool} (h : zs.length = F.doors.length) (h' : zs'.length = F.doors.length) :
    bitsOf F zs = bitsOf F zs' ↔ zs = zs' := by
  refine ⟨fun e => List.ext_getElem (h.trans h'.symm) fun i h1 h2 => ?_, fun e => e ▸ rfl⟩
  have := congrFun e ⟨i, h ▸ h1⟩
  simp only [bitsOf] at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem bitsOf_set {zs : List Bool} (h : zs.length = F.doors.length) (i : Fin F.doors.length) (v : Bool) :
    bitsOf F (zs.set i v) = Function.update (bitsOf F zs) i v := by
  funext j
  by_cases e : j = i
  · subst e
    have hj : (j : ℕ) < zs.length := by have := j.2; omega
    simp [bitsOf, List.getD_eq_getElem?_getD, List.getElem?_set_self hj]
  · rw [Function.update_of_ne e]
    simp only [bitsOf, List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h => e (Fin.ext h.symm))]

theorem set_iff {zs zs' : List Bool} (h : zs.length = F.doors.length) (h' : zs'.length = F.doors.length)
    (i : Fin F.doors.length) (v : Bool) :
    zs' = zs.set i v ↔ bitsOf F zs' = Function.update (bitsOf F zs) i v := by
  rw [← bitsOf_set h, bitsOf_inj h' (by simp [h])]

theorem push_mem {p : Bool × Bool} : Action.push ∈ actSet p ↔ p.1 = true := by simp [actSet]

theorem pull_mem {p : Bool × Bool} : Action.pull ∈ actSet p ↔ p.2 = true := by simp [actSet]

/-- **The test is correct.** -/
theorem stepB_iff {p : Bool × Bool} {c c' : Cell} {zs zs' : List Bool} (h : zs.length = F.doors.length)
    (h' : zs'.length = F.doors.length) :
    stepB p (F, ((c, zs), (c', zs'))) = true ↔ F.StepOC (actSet p) (c, bitsOf F zs) (c', bitsOf F zs') := by
  constructor
  · intro hs
    simp only [stepB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hs
    rcases hs with hw | ⟨rfl, k, hk, ho | hc⟩
    · simp only [walkB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, not_occBy_iff] at hw
      obtain ⟨rfl, ⟨b, e⟩, hn, rfl, hb, ho⟩ := hw
      exact .step (.walk (mem_nbrs.1 hn) ⟨hb, ho⟩)
    · let i : Fin F.doors.length := ⟨k, hk⟩
      simp only [openB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
        not_occBy_iff] at ho
      obtain ⟨⟨h0, hz⟩, ⟨b, e⟩, hn, hb, ⟨e', s⟩, hs, hf, hm⟩ := ho
      have hz' := (set_iff h h' i true).1 hz
      have hi : bitsOf F zs i = false := h0
      have hb' : (F.doors.get i).border = b := by rw [get_eq_getD]; exact hb.symm
      have hs' : OpensInto (F.doors.get i) e' s := by rw [get_eq_getD]; exact mem_openings.1 hs
      rw [hz']
      rcases hm with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
      · exact .step (.push (push_mem.2 hp) hi (hb' ▸ mem_nbrs.1 hn) hs' hf)
      · exact .step (.pull (pull_mem.2 hp) hi (hb' ▸ mem_nbrs.1 hn) hs' hf)
    · let i : Fin F.doors.length := ⟨k, hk⟩
      simp only [shutB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
        decide_eq_false_iff_not] at hc
      obtain ⟨⟨h0, hz⟩, hf, ⟨e, s⟩, hs, hm⟩ := hc
      have hz' := (set_iff h h' i false).1 hz
      have hi : bitsOf F zs i = true := h0
      have hf' := (not_occBy_iff' (zs := zs) i).1 hf
      have e1 : F.doors.getD k default = F.doors.get i := (get_eq_getD i).symm
      rw [e1] at hf' hs
      have hs' := mem_openings.1 hs
      rw [hz']
      rcases hm with ⟨hp, hw, ⟨b, e''⟩, hn, rfl, rfl⟩ | ⟨hp, rfl⟩
      · exact .pushShut (push_mem.2 hp) hi hs' (mem_nbrs.1 hn) hw hf'
      · exact .pullShut (pull_mem.2 hp) hi hs' hf'
  · intro hs
    generalize hx : (c, bitsOf F zs) = x at hs
    generalize hy : (c', bitsOf F zs') = y at hs
    simp only [stepB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    rcases hs with hs | ⟨hp, hi, ho, hb, hw, hf⟩ | ⟨hp, hi, ho, hf⟩
    · rcases hs with ⟨hb, ⟨hw, hf⟩⟩ | ⟨hp, hi, hb, ho, hf⟩ | ⟨hp, hi, hb, ho, hf⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        obtain ⟨rfl, e⟩ := Prod.mk.inj hy
        refine .inl ?_
        simp only [walkB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, not_occBy_iff]
        exact ⟨(bitsOf_inj h' h).1 e, (_, _), mem_nbrs.2 hb, rfl, hw, hf⟩
      all_goals
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
        obtain ⟨rfl, e⟩ := Prod.mk.inj hy
        rename_i i _
        refine .inr ⟨rfl, i, i.2, .inl ?_⟩
        simp only [openB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
          not_occBy_iff]
        rw [← get_eq_getD]
        refine ⟨⟨hi, (set_iff h h' i true).2 e⟩, (_, _), mem_nbrs.2 hb, rfl, (_, _), mem_openings.2 ho, hf, ?_⟩
      · exact .inl ⟨rfl, push_mem.1 hp⟩
      · exact .inr ⟨rfl, pull_mem.1 hp⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      obtain ⟨rfl, e⟩ := Prod.mk.inj hy
      rename_i i _
      refine .inr ⟨rfl, i, i.2, .inr ?_⟩
      simp only [shutB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
        decide_eq_false_iff_not]
      rw [← get_eq_getD]
      exact ⟨⟨hi, (set_iff h h' i false).2 e⟩, (not_occBy_iff' i).2 hf, (_, _), mem_openings.2 ho,
        .inl ⟨push_mem.1 hp, hw, (_, _), mem_nbrs.2 hb, rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      obtain ⟨rfl, e⟩ := Prod.mk.inj hy
      rename_i i _
      refine .inr ⟨rfl, i, i.2, .inr ?_⟩
      simp only [shutB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
        decide_eq_false_iff_not]
      rw [← get_eq_getD]
      exact ⟨⟨hi, (set_iff h h' i false).2 e⟩, (not_occBy_iff' i).2 hf, (_, _), mem_openings.2 ho,
        .inr ⟨pull_mem.1 hp, rfl⟩⟩

end

end Doors.Motion

/-! ### Polynomial time -/

namespace Doors.Motion

open Cslib.Complexity Turing.MultiTapeTM

/-- Encoding of states. -/
abbrev encSt : St ↪ List Bool := encProd encPoint (encList encBool)

/-- Encoding of the input of `stepB`. -/
abbrev encStep2 : Floor × (St × St) ↪ List Bool := encProd encFloor (encProd encSt encSt)

theorem computable_occOne : ComputableInPolyTime occOne (encProd (encProd encDoor encBool) encBorder) encBool := by
  have o := computable_openings
  have eb := computable_eqBorder
  have bd := computable_border
  unfold occOne; polytime

theorem computable_occBy : ComputableInPolyTime occBy
    (encProd (encProd (encProd (encList encDoor) (encList encBool)) encUnary) encBorder) encBool := by
  have h := computable_occOne
  unfold occBy; polytime

theorem computable_walkB : ComputableInPolyTime walkB encStep2 encBool := by
  have h := computable_occBy
  have n := computable_nbrs
  have d := computable_doors
  have w := computable_walls
  have ec := computable_eqCell
  unfold walkB; polytime

theorem computable_openB (p : Bool × Bool) : ComputableInPolyTime (openB p) (encProd encStep2 encUnary) encBool := by
  have h := computable_occBy
  have n := computable_nbrs
  have d := computable_doors
  have o := computable_openings
  have bd := computable_border
  have ec := computable_eqCell
  have eb := computable_eqBorder
  unfold openB; polytime

theorem computable_shutB (p : Bool × Bool) : ComputableInPolyTime (shutB p) (encProd encStep2 encUnary) encBool := by
  have h := computable_occBy
  have n := computable_nbrs
  have d := computable_doors
  have w := computable_walls
  have o := computable_openings
  have bd := computable_border
  have ec := computable_eqCell
  have eb := computable_eqBorder
  unfold shutB; polytime

theorem computable_stepB (p : Bool × Bool) : ComputableInPolyTime (stepB p) encStep2 encBool := by
  have a := computable_walkB
  have b := computable_openB p
  have c := computable_shutB p
  have d := computable_doors
  have ec := computable_eqCell
  unfold stepB; polytime

end Doors.Motion
