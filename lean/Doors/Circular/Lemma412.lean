import Doors.Circular.Lemma32
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain

/-!
# Moving doors is in PSPACE (thesis, Lemma 4.12)

A placement of `n` doors is a word of `2 n` bits. Savitch's procedure searches the graph of all
placements in polynomial space.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Relation

/-! ### Placements as words -/

/-- Read a word as an assignment. -/
def bitAt (b : List Bool) (n : ℕ) : Bool := b.getD n false

/-- Write a placement as a word. -/
def placementBits (l : List Orientation) : List Bool := l.flatMap fun o => [o.side, o.hinge]

theorem length_placementBits (l : List Orientation) : (placementBits l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons o l ih => simp only [placementBits, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

theorem placementBits_getD (l : List Orientation) : ∀ i < l.length,
    (⟨bitAt (placementBits l) (2 * i), bitAt (placementBits l) (2 * i + 1)⟩ : Orientation) =
      l.getD i default := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons o l ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have := ih i (by simpa using hi)
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
      simpa [bitAt, placementBits] using this

theorem assigned_placementBits {D : List Threshold} {l : List Orientation} (h : l.length = D.length) :
    assigned D (bitAt (placementBits l)) = readList l :=
  funext fun i => placementBits_getD l i (by rw [h]; exact i.2)

/-- The word of a placement. -/
def placementWord {D : List Threshold} (p : Placement D) : List Bool := placementBits (List.ofFn p)

theorem readList_ofFn {D : List Threshold} (p : Placement D) :
    (readList (List.ofFn p) : Placement D) = p := by
  funext i
  rw [readList, List.getD_eq_getElem _ _ (by simp)]
  simp

theorem ofFn_readList {D : List Threshold} {l : List Orientation} (h : l.length = D.length) :
    List.ofFn (readList l : Placement D) = l := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp [readList, h2]

theorem assigned_placementWord {D : List Threshold} (p : Placement D) :
    assigned D (bitAt (placementWord p)) = p := by
  rw [placementWord, assigned_placementBits (by simp), readList_ofFn]

theorem length_placementWord {D : List Threshold} (p : Placement D) :
    (placementWord p).length = 2 * D.length := by
  rw [placementWord, length_placementBits, List.length_ofFn]

/-! ### Moves -/

/-- The formula is satisfied by the word. -/
def evalBits (φ : CNF ℕ) (b : List Bool) : Bool := φ.all fun c => c.any fun l => bitAt b l.1 == l.2

theorem evalBits_eq (φ : CNF ℕ) (b : List Bool) : evalBits φ b = φ.eval (bitAt b) := by
  rfl

/-- The words agree on the door `j`. -/
def sameDoor (b b' : List Bool) (j : ℕ) : Bool :=
  (bitAt b (2 * j) == bitAt b' (2 * j)) && (bitAt b (2 * j + 1) == bitAt b' (2 * j + 1))

/-- At most one door changes, and the new placement is legal. -/
def moveTest (D : List Threshold) (b b' : List Bool) : Bool :=
  evalBits (doorCNF D) b' && (List.range D.length).any fun i => (List.range D.length).all fun j =>
    decide (j = i) || sameDoor b b' j

theorem sameDoor_iff {D : List Threshold} {b b' : List Bool} {j : Fin D.length} :
    sameDoor b b' j = true ↔ assigned D (bitAt b) j = assigned D (bitAt b') j := by
  simp [sameDoor, assigned]

theorem moveTest_iff {D : List Threshold} (hD : ValidThresholds D) {b b' : List Bool} :
    moveTest D b b' = true ↔ Legal .circular D (assigned D (bitAt b')) ∧
      ∃ i, ∀ j, j ≠ i → assigned D (bitAt b) j = assigned D (bitAt b') j := by
  rw [moveTest, Bool.and_eq_true, evalBits_eq, eval_doorCNF, circularLegal_iff hD]
  refine and_congr Iff.rfl ?_
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, fun j hj => sameDoor_iff.1 ((h j j.2).resolve_left fun e => hj (Fin.ext e))⟩
  · rintro ⟨i, h⟩
    refine ⟨i, i.2, fun j hj => ?_⟩
    by_cases e : j = i
    · exact .inl e
    · exact .inr ((sameDoor_iff (j := ⟨j, hj⟩)).2 (h _ fun c => e (congrArg Fin.val c)))

/-- Savitch's procedure decides whether a placement can be reached. -/
theorem reach_moveTest_iff {D : List Threshold} (hD : ValidThresholds D) {s t : List Orientation}
    (hs : s.length = D.length) (ht : t.length = D.length) :
    Cslib.Reachability.reach (moveTest D) (2 * D.length) (2 * D.length) (placementBits s)
      (placementBits t) = true ↔
      Reaches (Legal .circular D) (readList s) (readList t) := by
  rw [Cslib.Reachability.reach_iff (by rw [length_placementBits, hs]) (by rw [length_placementBits, ht])]
  constructor
  · intro h
    have h := h.reflTransGen
    rw [← assigned_placementBits hs, ← assigned_placementBits ht]
    generalize placementBits t = v at h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      obtain ⟨hl, i, hi⟩ := (moveTest_iff hD).1 hbc.2.2
      by_cases e : assigned D (bitAt b) i = assigned D (bitAt c) i
      · have : assigned D (bitAt b) = assigned D (bitAt c) := funext fun j => by
          by_cases hj : j = i
          · rw [hj, e]
          · exact hi j hj
        rw [← this]; exact ih
      · exact ih.tail ⟨hl, i, e, hi⟩
  · intro h
    have hc : Nat.card (Placement D) ≤ 2 ^ (2 * D.length) + 1 := by
      have : Fintype.card Orientation = 4 := by decide
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, this, Fintype.card_fin, pow_mul]
      norm_num
    have hw := (reflTransGen_iff_relatesWithinSteps hc).1 h
    have hh := hw.map
      (r' := fun a b => a.length = 2 * D.length ∧ b.length = 2 * D.length ∧ moveTest D a b = true)
      (fun q : Placement D => placementWord q) (fun a b hab => by
        refine ⟨length_placementWord a, length_placementWord b, (moveTest_iff hD).2 ?_⟩
        rw [assigned_placementWord, assigned_placementWord]
        obtain ⟨hl, i, -, hi⟩ := hab
        exact ⟨hl, i, hi⟩)
    simpa only [placementWord, ofFn_readList hs, ofFn_readList ht] using hh

/-! ### Running time and space -/

theorem computable_placementBits : ComputableInPolyTime placementBits (encList encOrientation) encBits := by
  have h : ComputableInPolyTime placementBits (encList encOrientation) (encList encBool) := by
    unfold placementBits; polytime
  exact (bits_encList_polyTime encBool).2.comp h

theorem computable_evalBits : ComputableInPolyTime (fun x : CNF ℕ × List Bool => evalBits x.1 x.2)
    (encProd encCNF (encList encBool)) encBool := by
  unfold evalBits bitAt encCNF; polytime

theorem computable_moveTest : ComputableInPolyTime
    (fun x : List Threshold × (List Bool × List Bool) => moveTest x.1 x.2.1 x.2.2)
    (encProd (encList encThreshold) (encProd (encList encBool) (encList encBool))) encBool := by
  have h1 := computable_evalBits.comp ((computable_doorCNF.comp (.fst _ _)).prod
    ((ComputableInPolyTime.snd (encList encBool) (encList encBool)).comp (.snd (encList encThreshold) _)))
  have h2 : ComputableInPolyTime (fun x : List Threshold × (List Bool × List Bool) =>
      (List.range x.1.length).any fun i => (List.range x.1.length).all fun j =>
        decide (j = i) || sameDoor x.2.1 x.2.2 j)
      (encProd (encList encThreshold) (encProd (encList encBool) (encList encBool))) encBool := by
    unfold sameDoor bitAt; polytime
  exact ComputableInPolyTime.bool_and' h1 h2

/-- Fit a word to a length. -/
def fitBits (n : ℕ) (t : List Bool) : List Bool := t.take n ++ List.replicate (n - t.length) false

theorem length_fitBits (n : ℕ) (t : List Bool) : (fitBits n t).length = n := by
  simp only [fitBits, List.length_append, List.length_take, List.length_replicate]; omega

theorem fitBits_eq {n : ℕ} {t : List Bool} (ht : t.length = n) : fitBits n t = t := by
  simp [fitBits, ← ht]

theorem computable_fitBits : ComputableInPolyTime (fun x : ℕ × List Bool => fitBits x.1 x.2)
    (encProd encUnary encBits) encBits := by
  have hp : ComputableInPolyTime (fun x : ℕ × List Bool => List.replicate (x.1 - x.2.length) false)
      (encProd encUnary encBits) encBits := by fun_prop
  unfold fitBits; fun_prop

/-- The search among all placements. -/
def searchTest (x : ReconfigurationInstance) : Bool :=
  Cslib.Reachability.reach (moveTest x.thresholds) (2 * x.thresholds.length) (2 * x.thresholds.length)
    (fitBits (2 * x.thresholds.length) (placementBits x.start))
    (fitBits (2 * x.thresholds.length) (placementBits x.goal))

/-- The conditions on the instance. -/
def startTest (x : ReconfigurationInstance) : Bool :=
  (validBool x.thresholds && (decide (x.start.length = x.thresholds.length) &&
    decide (x.goal.length = x.thresholds.length))) &&
      evalBits (doorCNF x.thresholds) (placementBits x.start)

theorem searchTest_polySpace : ComputableInPolySpace searchTest encReconfiguration encBool := by
  have d : ComputableInPolyTime (fun x : ReconfigurationInstance => x.thresholds) encReconfiguration
      (encList encThreshold) := by polytime
  have s : ComputableInPolyTime (fun x : ReconfigurationInstance => x.start) encReconfiguration
      (encList encOrientation) := by polytime
  have g : ComputableInPolyTime (fun x : ReconfigurationInstance => x.goal) encReconfiguration
      (encList encOrientation) := by polytime
  have dbl : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary := by polytime
  have n := dbl.comp ((ComputableInPolyTime.length_list encThreshold).comp d)
  have hu := computable_fitBits.comp (n.prod (computable_placementBits.comp s))
  have hv := computable_fitBits.comp (n.prod (computable_placementBits.comp g))
  have b := (bits_encList_polyTime encBool).1
  have f := ComputableInPolyTime.fst (encProd encBits encBits) encReconfiguration
  have he : ComputableInPolyTime (fun q : (List Bool × List Bool) × ReconfigurationInstance =>
      moveTest q.2.thresholds q.1.1 q.1.2) (encProd (encProd encBits encBits) encReconfiguration) encBool :=
    computable_moveTest.comp ((d.comp (.snd _ _)).prod
      ((b.comp ((ComputableInPolyTime.fst _ _).comp f)).prod (b.comp ((ComputableInPolyTime.snd _ _).comp f))))
  exact ComputableInPolySpace.reach (edge := fun x => moveTest x.thresholds) (.of_polyTime n)
    (.of_polyTime n) (.of_polyTime hu) (.of_polyTime hv) (.of_polyTime he)
    fun x => ⟨length_fitBits _ _, length_fitBits _ _⟩

theorem computable_startTest : ComputableInPolyTime startTest encReconfiguration encBool := by
  have d : ComputableInPolyTime (fun x : ReconfigurationInstance => x.thresholds) encReconfiguration
      (encList encThreshold) := by polytime
  have s : ComputableInPolyTime (fun x : ReconfigurationInstance => x.start) encReconfiguration
      (encList encOrientation) := by polytime
  have h1 : ComputableInPolyTime (fun x : ReconfigurationInstance =>
      decide (x.start.length = x.thresholds.length) && decide (x.goal.length = x.thresholds.length))
      encReconfiguration encBool := by polytime
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' (computable_validBool.comp d) h1)
    (computable_evalBits.comp ((computable_doorCNF.comp d).prod
      ((bits_encList_polyTime encBool).1.comp (computable_placementBits.comp s))))

theorem doorReconfiguration_iff (x : ReconfigurationInstance) :
    x ∈ DoorReconfiguration ↔ (startTest x && searchTest x) = true := by
  simp only [startTest, Bool.and_eq_true, decide_eq_true_eq, validBool_iff]
  constructor
  · rintro ⟨hD, hs, hg, hl, hr⟩
    refine ⟨⟨⟨hD, hs, hg⟩, ?_⟩, ?_⟩
    · rw [evalBits_eq, eval_doorCNF, assigned_placementBits hs]
      exact (circularLegal_iff hD _).1 hl
    · rw [searchTest, fitBits_eq (by rw [length_placementBits, hs]),
        fitBits_eq (by rw [length_placementBits, hg])]
      exact (reach_moveTest_iff hD hs hg).2 hr
  · rintro ⟨⟨⟨hD, hs, hg⟩, hl⟩, hr⟩
    rw [searchTest, fitBits_eq (by rw [length_placementBits, hs]),
      fitBits_eq (by rw [length_placementBits, hg])] at hr
    rw [evalBits_eq, eval_doorCNF, assigned_placementBits hs] at hl
    exact ⟨hD, hs, hg, (circularLegal_iff hD _).2 hl, (reach_moveTest_iff hD hs hg).1 hr⟩

/-- DoorReconfiguration is in PSPACE. -/
theorem doorReconfiguration_mem_PSPACE : DoorReconfiguration ∈ PSPACE encReconfiguration :=
  ⟨fun x => startTest x && searchTest x, (ComputableInPolySpace.of_polyTime .bool_and).comp
    ((ComputableInPolySpace.of_polyTime computable_startTest).prod searchTest_polySpace),
    doorReconfiguration_iff⟩

/-! ### Replacing one door -/

/-- Read a word as a list of orientations. -/
def wordOrientations (n : ℕ) (t : List Bool) : List Orientation :=
  (List.range n).map fun i => ⟨bitAt t (2 * i), bitAt t (2 * i + 1)⟩

theorem readList_wordOrientations {D : List Threshold} (t : List Bool) :
    (readList (wordOrientations D.length t) : Placement D) = assigned D (bitAt t) := by
  funext i
  rw [readList, List.getD_eq_getElem _ _ (by simp [wordOrientations])]
  simp [wordOrientations, assigned]

/-- Guess the final placement. -/
def toReconfiguration (x : ReplacementInstance × List Bool) : ReconfigurationInstance :=
  ⟨x.1.thresholds, x.1.placement, wordOrientations x.1.thresholds.length x.2⟩

/-- The door has the desired orientation in the final placement. -/
def goalTest (x : ReplacementInstance × List Bool) : Bool :=
  decide (x.1.target < x.1.thresholds.length) &&
    decide ((wordOrientations x.1.thresholds.length x.2).getD x.1.target default = x.1.goal)

theorem doorReplacement_iff (x : ReplacementInstance) : x ∈ DoorReplacement ↔
    ∃ t : List Bool, t.length = 2 * x.thresholds.length ∧
      (x, t) ∈ toReconfiguration ⁻¹' DoorReconfiguration ∩ {y | goalTest y = true} := by
  constructor
  · rintro ⟨hD, hp, hl, ht, p, hr, hg⟩
    refine ⟨placementWord p, length_placementWord p, ⟨hD, hp, by simp [toReconfiguration, wordOrientations],
      hl, ?_⟩, ?_⟩
    · have e : (readList (wordOrientations x.thresholds.length (placementWord p)) :
          Placement x.thresholds) = p := (readList_wordOrientations _).trans (assigned_placementWord p)
      change Reaches (Legal .circular x.thresholds) (readList x.placement)
        (readList (wordOrientations x.thresholds.length (placementWord p)))
      rw [e]; exact hr
    · have e := congrFun (readList_wordOrientations (D := x.thresholds) (placementWord p)) ⟨x.target, ht⟩
      rw [assigned_placementWord, hg] at e
      change goalTest (x, placementWord p) = true
      rw [goalTest, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨ht, e⟩
  · rintro ⟨t, -, ⟨hD, hp, -, hl, hr⟩, hg⟩
    change goalTest (x, t) = true at hg
    rw [goalTest, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hg
    exact ⟨hD, hp, hl, hg.1, _, hr, hg.2⟩

/-- **Lemma 4.12.** -/
theorem doorReplacement_mem_PSPACE' : DoorReplacement ∈ PSPACE encReplacement := by
  have d : ComputableInPolyTime (fun x : ReplacementInstance × List Bool => x.1.thresholds)
      (encProd encReplacement encBits) (encList encThreshold) := by polytime
  have p : ComputableInPolyTime (fun x : ReplacementInstance × List Bool => x.1.placement)
      (encProd encReplacement encBits) (encList encOrientation) := by polytime
  have w : ComputableInPolyTime (fun x : ℕ × List Bool => wordOrientations x.1 x.2)
      (encProd encUnary (encList encBool)) (encList encOrientation) := by
    have r : ComputableInPolyTime (fun x : ℕ × List Bool => List.range x.1)
        (encProd encUnary (encList encBool)) (encList encNat) := ComputableInPolyTime.range_binary.comp (.fst _ _)
    refine ComputableInPolyTime.mapWithInput r ?_
    unfold bitAt; polytime
  have o := w.comp (((ComputableInPolyTime.length_list encThreshold).comp d).prod
    ((bits_encList_polyTime encBool).1.comp (.snd _ _)))
  have hr : ComputableInPolyTime toReconfiguration (encProd encReplacement encBits) encReconfiguration :=
    encReconfiguration_mk_polyTime d p o
  have hg : ComputableInPolyTime goalTest (encProd encReplacement encBits) encBool := by
    have h1 : ComputableInPolyTime (fun x : ReplacementInstance × List Bool =>
        decide (x.1.target < x.1.thresholds.length)) (encProd encReplacement encBits) encBool := by polytime
    have t : ComputableInPolyTime (fun x : ReplacementInstance × List Bool => x.1.target)
        (encProd encReplacement encBits) encNat := by polytime
    have g : ComputableInPolyTime (fun x : ReplacementInstance × List Bool => x.1.goal)
        (encProd encReplacement encBits) encOrientation := by polytime
    have q : ComputableInPolyTime (fun x : (List Orientation × ℕ) × Orientation =>
        decide (x.1.1.getD x.1.2 default = x.2)) (encProd (encProd (encList encOrientation) encNat) encOrientation)
        encBool := by polytime
    exact ComputableInPolyTime.bool_and' h1 (q.comp ((o.prod t).prod g))
  have hred : PolyTimeReducible (encProd encReplacement encBits) encReconfiguration
      (toReconfiguration ⁻¹' DoorReconfiguration) DoorReconfiguration := ⟨_, hr, fun _ => Iff.rfl⟩
  have hgoal : {y | goalTest y = true} ∈ PSPACE (encProd encReplacement encBits) :=
    ⟨_, .of_polyTime hg, fun _ => Iff.rfl⟩
  have n : ComputableInPolyTime (fun x : ReplacementInstance => 2 * x.thresholds.length) encReplacement
      encUnary := by polytime
  have h := setOf_exists_mem_PSPACE (inter_mem_PSPACE
    (hred.mem_PSPACE doorReconfiguration_mem_PSPACE) hgoal) n
  convert h using 1
  exact Set.ext doorReplacement_iff

/-- The restriction to horizontal and vertical thresholds is in PSPACE as well. -/
theorem axisDoorReplacement_mem_PSPACE (L : ℕ) : AxisDoorReplacement L ∈ PSPACE encReplacement := by
  have d : ComputableInPolyTime (fun x : ReplacementInstance => x.thresholds)
      encReplacement (encList encThreshold) := by polytime
  have h : {x : ReplacementInstance | ∀ d ∈ x.thresholds, d.IsAxisParallel L} ∈ PSPACE encReplacement :=
    ⟨_, .of_polyTime ((computable_axisBool L).comp d), fun x =>
      (axisBool_iff (L := L) (D := x.thresholds)).symm⟩
  exact inter_mem_PSPACE doorReplacement_mem_PSPACE' h

end Doors
