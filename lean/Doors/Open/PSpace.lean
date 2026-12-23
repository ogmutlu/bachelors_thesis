import Doors.Open.Initial
import Doors.Open.Step
import Doors.Circular.Lemma412
import CslibFrontier.Foundations.Data.BitString.WordsOfLength

/-!
# The problems with closing are in PSPACE

A state of the agent is written as a word of fixed length: one bit for each cell of the enclosing box,
which marks the agent's cell, and one bit for each door. Savitch's search decides whether the target
can be reached.
-/

namespace Doors.Motion

open Cslib.Complexity Turing.MultiTapeTM Relation

/-! ### Words for states -/

/-- The code of a cell: one bit for each candidate cell. -/
def cellCode (x : List Cell × Cell) : List Bool := x.1.map fun a => decide (a = x.2)

/-- The cell of a code. -/
def cellOf (x : List Cell × List Bool) : Cell := (((x.1.zip x.2).filter (·.2)).map Prod.fst).headD default

theorem length_cellCode (l : List Cell) (c : Cell) : (cellCode (l, c)).length = l.length := by simp [cellCode]

theorem cellOf_cellCode {l : List Cell} {c : Cell} (h : c ∈ l) : cellOf (l, cellCode (l, c)) = c := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : a = c
    · subst e; simp [cellOf, cellCode]
    · have h' : c ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm e)
      have := ih h'
      simp only [cellOf, cellCode] at this ⊢
      simpa [e] using this

/-- The word of a state: the code of the cell, then the bits of the doors. -/
def word (x : Floor × St) : List Bool := cellCode (cells x.1.walls, x.2.1) ++ x.2.2

/-- The state of a word. -/
def unword (x : Floor × List Bool) : St :=
  (cellOf (cells x.1.walls, x.2.take (cells x.1.walls).length), x.2.drop (cells x.1.walls).length)

/-- The length of the words. -/
def stateWidth (F : Floor) : ℕ := (cells F.walls).length + F.doors.length

theorem length_word {F : Floor} {s : St} : (word (F, s)).length = (cells F.walls).length + s.2.length := by
  simp [word, length_cellCode]

theorem unword_word {F : Floor} {s : St} (h : s.1 ∈ cells F.walls) : unword (F, word (F, s)) = s := by
  obtain ⟨c, zs⟩ := s
  have hl := length_cellCode (cells F.walls) c
  simp only [unword, word, List.take_left' hl, List.drop_left' hl, cellOf_cellCode h]

theorem length_unword {F : Floor} {w : List Bool} (h : w.length = stateWidth F) : (unword (F, w)).2.length = F.doors.length := by
  simp [unword, h, stateWidth]

theorem bitsOf_ofFn {F : Floor} (z : Fin F.doors.length → Bool) : bitsOf F (List.ofFn z) = z := by
  funext i
  simp [bitsOf, List.getD_eq_getElem?_getD]

theorem ofFn_bitsOf {F : Floor} {o : List Bool} (h : o.length = F.doors.length) : List.ofFn (bitsOf F o) = o := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, bitsOf]
  rw [List.getD_eq_getElem _ _ h2]

/-! ### The search -/

/-- One action between words. -/
def edgeOf (p : Bool × Bool) (F : Floor) (a b : List Bool) : Bool := stepB p (F, (unword (F, a), unword (F, b)))

/-- **The search**: the first bits give the doors that are open at first, the second ones those at the end. -/
def searchOC (p : Bool × Bool) (x : (Floor × List Bool) × List Bool) : Bool :=
  Cslib.Reachability.reach (edgeOf p x.1.1) (stateWidth x.1.1) (stateWidth x.1.1)
    (fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.start, x.1.2))))
    (fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.target, x.2))))

theorem stepOC_cell {F : Floor} {A : Set Action} {B : (ℕ × ℕ) × (ℕ × ℕ)} (hB : BoxOk F B) {s t : F.State}
    (h : F.StepOC A s t) (hs : InBoxCell B s.1) : InBoxCell B t.1 := by
  rcases h with h | _ | _
  · rcases h with ⟨hb, hf⟩ | _ | _
    · exact hB.stay hs hb hf.1
    all_goals exact hs
  all_goals exact hs

theorem searchOC_iff {p : Bool × Bool} {F : Floor} (hE : F.Enclosed) {o z : List Bool} (ho : o.length = F.doors.length)
    (hz : z.length = F.doors.length) :
    searchOC p ((F, o), z) = true ↔
      ReflTransGen (F.StepOC (actSet p)) (F.start, bitsOf F o) (F.target, bitsOf F z) := by
  obtain ⟨B, hB⟩ := enclosed_iff.1 hE
  have inB : ∀ c ∈ [F.start, F.target], InBoxCell B c := hB.2.2.2.2.2.2
  have hs : F.start ∈ cells F.walls := mem_cells hB (inB _ (by simp))
  have ht : F.target ∈ cells F.walls := mem_cells hB (inB _ (by simp))
  have lu : (word (F, (F.start, o))).length = stateWidth F := by rw [length_word, ho]; rfl
  have lv : (word (F, (F.target, z))).length = stateWidth F := by rw [length_word, hz]; rfl
  simp only [searchOC]
  rw [fitBits_eq lu, fitBits_eq lv, Cslib.Reachability.reach_iff lu lv]
  constructor
  · intro h
    let g : List Bool → F.State := fun w => ((unword (F, w)).1, bitsOf F (unword (F, w)).2)
    have h1 : ReflTransGen (F.StepOC (actSet p)) (g (word (F, (F.start, o)))) (g (word (F, (F.target, z)))) :=
      h.reflTransGen.lift g fun a b hab => (stepB_iff (length_unword hab.1) (length_unword hab.2.1)).1 hab.2.2
    have e1 : g (word (F, (F.start, o))) = (F.start, bitsOf F o) := by
      simp only [g, unword_word (s := (F.start, o)) hs]
    have e2 : g (word (F, (F.target, z))) = (F.target, bitsOf F z) := by
      simp only [g, unword_word (s := (F.target, z)) ht]
    rwa [e1, e2] at h1
  · intro h
    let f : F.State → List Bool := fun s => word (F, (s.1, List.ofFn s.2))
    have lf : ∀ s, (f s).length = stateWidth F := fun s => by simp [f, length_word, stateWidth]
    have key : ∀ s, ReflTransGen (F.StepOC (actSet p)) (F.start, bitsOf F o) s → InBoxCell B s.1 ∧
        ReflTransGen (fun a b => a.length = stateWidth F ∧ b.length = stateWidth F ∧ edgeOf p F a b = true)
          (f (F.start, bitsOf F o)) (f s) := by
      intro s hs'
      induction hs' with
      | refl => exact ⟨inB _ (by simp), .refl⟩
      | @tail s t _ hst ih =>
        have ht' := stepOC_cell hB hst ih.1
        refine ⟨ht', ih.2.tail ⟨lf s, lf t, ?_⟩⟩
        simp only [edgeOf, f, unword_word (s := (s.1, List.ofFn s.2)) (mem_cells hB ih.1),
          unword_word (s := (t.1, List.ofFn t.2)) (mem_cells hB ht')]
        rw [stepB_iff (by simp) (by simp), bitsOf_ofFn, bitsOf_ofFn]
        exact hst
    have h2 := (key _ h).2
    simp only [f, ofFn_bitsOf ho, ofFn_bitsOf hz] at h2
    refine h2.relatesWithinSteps_of_encard_le ?_
    calc _ ≤ {x : List Bool | x.length = stateWidth F}.encard := by
          refine Set.encard_le_encard fun x hx => ?_
          rcases (hx : ReflTransGen _ _ x).cases_tail with rfl | ⟨y, -, hy⟩
          · exact lu
          · exact hy.2.1
      _ = 2 ^ stateWidth F := Cslib.BitString.encard_setOf_length_eq _
      _ ≤ _ := le_self_add

/-! ### Space -/

theorem computable_cellCode : ComputableInPolyTime cellCode (encProd (encList encPoint) encPoint) (encList encBool) := by
  have e := computable_eqCell
  unfold cellCode; polytime

theorem computable_cellOf : ComputableInPolyTime cellOf (encProd (encList encPoint) (encList encBool)) encPoint := by
  unfold cellOf; polytime

theorem computable_stateWidth : ComputableInPolyTime stateWidth encFloor encUnary := by
  have c := computable_cells
  have w := computable_walls
  have d := computable_doors
  unfold stateWidth; polytime

theorem computable_word : ComputableInPolyTime word (encProd encFloor encSt) (encList encBool) := by
  have c := computable_cells
  have w := computable_walls
  have cc := computable_cellCode
  unfold word; polytime

theorem computable_unword : ComputableInPolyTime unword (encProd encFloor (encList encBool)) encSt := by
  have c := computable_cells
  have w := computable_walls
  have co := computable_cellOf
  unfold unword; polytime

theorem searchOC_eq (p : Bool × Bool) : searchOC p = fun x => Cslib.Reachability.reach (edgeOf p x.1.1) (stateWidth x.1.1)
    (stateWidth x.1.1) (fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.start, x.1.2))))
    (fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.target, x.2)))) := rfl

/-- Encoding of the input of the search. -/
abbrev encSearch : (Floor × List Bool) × List Bool ↪ List Bool := encProd encFloorFrom encBits

theorem searchOC_polySpace (p : Bool × Bool) : ComputableInPolySpace (searchOC p) encSearch encBool := by
  have b := (bits_encList_polyTime encBool)
  have F : ComputableInPolyTime (fun x : (Floor × List Bool) × List Bool => x.1.1) encSearch encFloor := by polytime
  have n := computable_stateWidth.comp F
  have o : ComputableInPolyTime (fun x : (Floor × List Bool) × List Bool => x.1.2) encSearch (encList encBool) :=
    b.1.comp (by polytime)
  have z : ComputableInPolyTime (fun x : (Floor × List Bool) × List Bool => x.2) encSearch (encList encBool) :=
    b.1.comp (by polytime)
  have hu := computable_fitBits.comp (n.prod (b.2.comp (computable_word.comp (F.prod ((computable_start.comp F).prod o)))))
  have hv := computable_fitBits.comp (n.prod (b.2.comp (computable_word.comp (F.prod ((computable_target.comp F).prod z)))))
  have F' : ComputableInPolyTime (fun q : (List Bool × List Bool) × ((Floor × List Bool) × List Bool) => q.2.1.1)
      (encProd (encProd encBits encBits) encSearch) encFloor := F.comp (.snd _ _)
  have a : ComputableInPolyTime (fun q : (List Bool × List Bool) × ((Floor × List Bool) × List Bool) => q.1.1)
      (encProd (encProd encBits encBits) encSearch) (encList encBool) := b.1.comp (by polytime)
  have a' : ComputableInPolyTime (fun q : (List Bool × List Bool) × ((Floor × List Bool) × List Bool) => q.1.2)
      (encProd (encProd encBits encBits) encSearch) (encList encBool) := b.1.comp (by polytime)
  have he : ComputableInPolyTime (fun q : (List Bool × List Bool) × ((Floor × List Bool) × List Bool) =>
      edgeOf p q.2.1.1 q.1.1 q.1.2) (encProd (encProd encBits encBits) encSearch) encBool :=
    (computable_stepB p).comp (F'.prod ((computable_unword.comp (F'.prod a)).prod (computable_unword.comp (F'.prod a'))))
  have hu' : ComputableInPolyTime (fun x : (Floor × List Bool) × List Bool =>
      fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.start, x.1.2)))) encSearch encBits := hu
  have hv' : ComputableInPolyTime (fun x : (Floor × List Bool) × List Bool =>
      fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.target, x.2)))) encSearch encBits := hv
  have n' : ComputableInPolyTime (fun x : (Floor × List Bool) × List Bool => stateWidth x.1.1) encSearch encUnary := n
  have se : ComputableInPolySpace (fun q : (List Bool × List Bool) × ((Floor × List Bool) × List Bool) =>
      edgeOf p q.2.1.1 q.1.1 q.1.2) (encProd (encProd encBits encBits) encSearch) encBool :=
    ComputableInPolySpace.of_polyTime he
  have sn : ComputableInPolySpace (fun x : (Floor × List Bool) × List Bool => stateWidth x.1.1) encSearch encUnary :=
    ComputableInPolySpace.of_polyTime n'
  have su : ComputableInPolySpace (fun x : (Floor × List Bool) × List Bool =>
      fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.start, x.1.2)))) encSearch encBits := ComputableInPolySpace.of_polyTime hu'
  have sv : ComputableInPolySpace (fun x : (Floor × List Bool) × List Bool =>
      fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.target, x.2)))) encSearch encBits := ComputableInPolySpace.of_polyTime hv'
  have hl : ∀ x : (Floor × List Bool) × List Bool,
      (fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.start, x.1.2)))).length = stateWidth x.1.1 ∧
        (fitBits (stateWidth x.1.1) (word (x.1.1, (x.1.1.target, x.2)))).length = stateWidth x.1.1 :=
    fun x => ⟨length_fitBits _ _, length_fitBits _ _⟩
  have r := ComputableInPolySpace.reach (α := (Floor × List Bool) × List Bool) (encA := encSearch)
    (edge := fun (x : (Floor × List Bool) × List Bool) => edgeOf p x.1.1) sn sn su sv se hl
  rw [searchOC_eq]
  exact r

/-! ### Well-formed instances -/

/-- The borders that a door occupies. -/
def occList (x : Door × Bool) : List Border := if x.2 then (openings x.1).map Prod.snd else [x.1.border]

theorem mem_occList {d : Door} {o : Bool} {b : Border} : b ∈ occList (d, o) ↔ occOne ((d, o), b) = true := by
  cases o
  · simp only [occList, occOne, Bool.false_eq_true, ite_false, List.mem_singleton, decide_eq_true_eq]
    exact eq_comm
  · simp only [occList, occOne, ite_true, List.mem_map, List.any_eq_true, decide_eq_true_eq]

/-- Test for a consistent start. -/
def consT (x : List Door × List Bool) : Bool :=
  (List.range x.1.length).all fun i => (List.range x.1.length).all fun j => decide (i = j) ||
    (occList (x.1.getD i default, x.2.getD i false)).all fun b => !occOne ((x.1.getD j default, x.2.getD j false), b)

theorem occupies_iff_occOne {F : Floor} {o : List Bool} (i : Fin F.doors.length) (b : Border) :
    F.DoorOccupies (bitsOf F o) i b ↔ occOne ((F.doors.getD i default, o.getD i false), b) = true := by
  rw [occOne_iff, ← get_eq_getD]; rfl

theorem consT_iff {F : Floor} {o : List Bool} : consT (F.doors, o) = true ↔ F.Consistent (bitsOf F o) := by
  simp only [consT, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Floor.Consistent]
  constructor
  · intro h i j hij b hi hj
    rcases h i i.2 j j.2 with e | h2
    · exact hij (Fin.ext e)
    · have h3 := h2 b (mem_occList.2 ((occupies_iff_occOne i b).1 hi))
      rw [(occupies_iff_occOne j b).1 hj] at h3
      exact Bool.noConfusion h3
  · intro h i hi j hj
    by_cases e : i = j
    · exact .inl e
    · refine .inr fun b hb => Bool.eq_false_iff.2 fun hj' => ?_
      exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun h => e (congrArg Fin.val h)) b ((occupies_iff_occOne ⟨i, hi⟩ b).2 (mem_occList.1 hb))
        ((occupies_iff_occOne ⟨j, hj⟩ b).2 hj')

/-- Test for well-formed instances. -/
def wellT (x : FloorFrom) : Bool :=
  ((enclosedT x.1 && decide (x.1.doors.map Door.border).Nodup) && x.1.doors.all fun d => !decide (d.border ∈ x.1.walls)) &&
    (decide (x.2.length = x.1.doors.length) && consT (x.1.doors, x.2))

theorem wellT_iff {x : FloorFrom} : wellT x = true ↔ WellStarted x := by
  simp only [wellT, Bool.and_eq_true, enclosedT_iff, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, consT_iff, WellStarted, Floor.ValidOC, Floor.Valid]
  rfl

theorem computable_occList : ComputableInPolyTime occList (encProd encDoor encBool) (encList encBorder) := by
  have o := computable_openings
  have bd := computable_border
  unfold occList; polytime

theorem computable_consT : ComputableInPolyTime consT (encProd (encList encDoor) (encList encBool)) encBool := by
  have o := computable_occOne
  have l := computable_occList
  unfold consT; polytime

theorem computable_wellT : ComputableInPolyTime wellT encFloorFrom encBool := by
  have e := computable_enclosedT
  have c := computable_consT
  have d := computable_doors
  have w := computable_walls
  have bd := computable_border
  have b := (bits_encList_polyTime encBool).1
  have m : ComputableInPolyTime (fun D : List Door => D.map Door.border) (encList encDoor) (encList encBorder) :=
    ComputableInPolyTime.map computable_border
  have nd : ComputableInPolyTime (fun x : FloorFrom => decide (x.1.doors.map Door.border).Nodup) encFloorFrom encBool :=
    .decide_nodup (m.comp (d.comp (.fst _ _)))
  have mw : ComputableInPolyTime (fun x : FloorFrom × Door => decide (x.2.border ∈ x.1.1.walls))
      (encProd encFloorFrom encDoor) encBool :=
    .decide_mem (w.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))) (bd.comp (.snd _ _))
  have z : ComputableInPolyTime (fun x : FloorFrom => x.2) encFloorFrom (encList encBool) := b.comp (.snd _ _)
  unfold wellT; polytime

/-! ### Membership in PSPACE -/

theorem solvableFrom_iff {p : Bool × Bool} {x : FloorFrom} (hE : x.1.Enclosed) (hl : x.2.length = x.1.doors.length) :
    x.1.SolvableOCFrom (actSet p) x.2 ↔ ∃ w : List Bool, w.length = x.1.doors.length ∧ searchOC p (x, w) = true := by
  obtain ⟨F, o⟩ := x
  constructor
  · rintro ⟨z, h⟩
    refine ⟨List.ofFn z, by simp, (searchOC_iff hE hl (by simp)).2 ?_⟩
    rw [bitsOf_ofFn]; exact h
  · rintro ⟨w, hw, h⟩
    exact ⟨_, (searchOC_iff hE hl hw).1 h⟩

/-- **The problems with closing are in PSPACE**, also when some doors are open at first. -/
theorem from_mem_PSPACE (p : Bool × Bool) :
    {x : FloorFrom | WellStarted x ∧ x.1.SolvableOCFrom (actSet p) x.2} ∈ PSPACE encFloorFrom := by
  have hB : {y : FloorFrom × List Bool | searchOC p y = true} ∈ PSPACE (encProd encFloorFrom encBits) :=
    ⟨_, searchOC_polySpace p, fun _ => Iff.rfl⟩
  have hℓ : ComputableInPolyTime (fun x : FloorFrom => x.1.doors.length) encFloorFrom encUnary := by
    have d := computable_doors; polytime
  have h1 := setOf_exists_mem_PSPACE hB hℓ
  have h2 : {x : FloorFrom | wellT x = true} ∈ PSPACE encFloorFrom := ⟨_, .of_polyTime computable_wellT, fun _ => Iff.rfl⟩
  convert inter_mem_PSPACE h2 h1 using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, wellT_iff]
  constructor
  · rintro ⟨hw, hs⟩; exact ⟨hw, (solvableFrom_iff hw.1.1.1 hw.2.1).1 hs⟩
  · rintro ⟨hw, hs⟩; exact ⟨hw, (solvableFrom_iff hw.1.1.1 hw.2.1).2 hs⟩

theorem pushOpenCloseDoorsFrom_mem_PSPACE : PushOpenCloseDoorsFrom ∈ PSPACE encFloorFrom := by
  have h := from_mem_PSPACE (true, false); rwa [actSet_push] at h

theorem pullOpenCloseDoorsFrom_mem_PSPACE : PullOpenCloseDoorsFrom ∈ PSPACE encFloorFrom := by
  have h := from_mem_PSPACE (false, true); rwa [actSet_pull] at h

theorem pushPullOpenCloseDoorsFrom_mem_PSPACE : PushPullOpenCloseDoorsFrom ∈ PSPACE encFloorFrom := by
  have h := from_mem_PSPACE (true, true); rwa [actSet_both] at h

/-- All doors closed at first. -/
theorem wellStarted_closed {F : Floor} (h : F.ValidOC) : WellStarted (F, List.replicate F.doors.length false) := by
  refine ⟨h, by simp, fun i j hij b hi hj => hij ?_⟩
  have e : ∀ k : Fin F.doors.length, (fun i => (List.replicate F.doors.length false).getD i false) k = false := by
    intro k; simp [List.getD_eq_getElem?_getD]
  simp only [Floor.DoorOccupies, e, Bool.false_eq_true, ite_false] at hi hj
  have hN := List.nodup_iff_injective_get.1 h.1.2
  refine Fin.ext (Fin.mk.inj_iff.1 (hN (a₁ := ⟨i, by simp⟩) (a₂ := ⟨j, by simp⟩) ?_))
  simp only [List.get_eq_getElem, List.getElem_map]
  exact hi.trans hj.symm

theorem closed_iff {F : Floor} {A : Set Action} : F.SolvableOC A ↔ F.SolvableOCFrom A (List.replicate F.doors.length false) := by
  have e : (fun i : Fin F.doors.length => (List.replicate F.doors.length false).getD i false) = fun _ => false := by
    funext i; simp [List.getD_eq_getElem?_getD]
  simp only [Floor.SolvableOC, Floor.SolvableOCFrom, e]

/-- The problems of the thesis, where all doors are closed at first, are in PSPACE. -/
theorem closed_mem_PSPACE (p : Bool × Bool) : {F : Floor | F.ValidOC ∧ F.SolvableOC (actSet p)} ∈ PSPACE encFloor := by
  have hr : ComputableInPolyTime (fun F : Floor => (F, List.replicate F.doors.length false)) encFloor encFloorFrom := by
    have d := computable_doors
    have b := (bits_encList_polyTime encBool).2
    polytime
  refine PolyTimeReducible.mem_PSPACE ⟨_, hr, fun F => ?_⟩ (from_mem_PSPACE p)
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨wellStarted_closed h.1, closed_iff.1 h.2⟩, fun h => ⟨h.1.1, closed_iff.2 h.2⟩⟩

theorem pushOpenCloseDoors_mem_PSPACE : PushOpenCloseDoors ∈ PSPACE encFloor := by
  have h := closed_mem_PSPACE (true, false); rwa [actSet_push] at h

theorem pullOpenCloseDoors_mem_PSPACE : PullOpenCloseDoors ∈ PSPACE encFloor := by
  have h := closed_mem_PSPACE (false, true); rwa [actSet_pull] at h

theorem pushPullOpenCloseDoors_mem_PSPACE : PushPullOpenCloseDoors ∈ PSPACE encFloor := by
  have h := closed_mem_PSPACE (true, true); rwa [actSet_both] at h

end Doors.Motion
