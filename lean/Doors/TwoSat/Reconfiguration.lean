import Doors.TwoSat.Majority

/-!
# 2-SAT Reconfiguration is in P (thesis, Theorem 4.5)

The greedy algorithm: as long as possible, flip a variable whose value differs from the goal, if
this keeps the formula satisfied.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Assignments given by lists of true variables -/

/-- Flip a variable in an assignment that is given by the list of its true variables. -/
def flipIn (l : List ℕ) (x : ℕ) : List ℕ :=
  if x ∈ l then l.filter (fun y => decide (y ≠ x)) else x :: l

theorem trueOn_flipIn (l : List ℕ) (x : ℕ) :
    trueOn (flipIn l x) = Function.update (trueOn l) x (!trueOn l x) := by
  funext y
  by_cases hy : y = x
  · subst hy
    by_cases hx : y ∈ l <;> simp [flipIn, trueOn, hx]
  · by_cases hx : x ∈ l <;> simp [flipIn, trueOn, hx, hy]

/-- Evaluation of a formula under such an assignment. -/
def evalOn (φ : CNF ℕ) (l : List ℕ) : Bool := φ.all fun c => c.any fun p => decide (p.1 ∈ l) == p.2

theorem evalOn_eq (φ : CNF ℕ) (l : List ℕ) : evalOn φ l = φ.eval (trueOn l) := rfl

/-! ### The greedy algorithm -/

/-- One step: flip the first variable that differs from the goal and may be flipped. -/
def greedyStep (φ : CNF ℕ) (t l : List ℕ) : List ℕ :=
  ((φ.vars.find? fun x => (decide (x ∈ l) != decide (x ∈ t)) && evalOn φ (flipIn l x)).map
    (flipIn l)).getD l

/-- As many steps as there are occurrences of variables. -/
def greedy (φ : CNF ℕ) (t l : List ℕ) : List ℕ := φ.vars.foldl (fun l _ => greedyStep φ t l) l

/-- The two assignments agree on all variables of the formula. -/
def agree (φ : CNF ℕ) (l t : List ℕ) : Bool :=
  φ.vars.all fun x => decide (x ∈ l) == decide (x ∈ t)

theorem agree_iff {φ : CNF ℕ} {l t : List ℕ} :
    agree φ l t = true ↔ ∀ x ∈ φ.vars, trueOn l x = trueOn t x := by
  simp [agree, trueOn]

/-- The variables on which two assignments differ. -/
def differ (φ : CNF ℕ) (l t : List ℕ) : Finset ℕ :=
  φ.vars.toFinset.filter fun x => trueOn l x ≠ trueOn t x

theorem differ_eq_empty {φ : CNF ℕ} {l t : List ℕ} : differ φ l t = ∅ ↔ agree φ l t = true := by
  simp [differ, agree_iff, Finset.filter_eq_empty_iff]

/-- The assignment `t` can be reached from `l`, up to variables that do not occur. -/
def CanReach (φ : CNF ℕ) (l t : List ℕ) : Prop :=
  ∃ u, Flips φ (trueOn l) u ∧ ∀ x ∈ φ.vars, u x = trueOn t x

/-- A greedy step does nothing or flips a variable that differs from the goal. -/
theorem greedyStep_cases (φ : CNF ℕ) (t l : List ℕ) :
    (greedyStep φ t l = l ∧ ∀ x ∈ φ.vars, trueOn l x ≠ trueOn t x →
      φ.eval (trueOn (flipIn l x)) = false) ∨
    ∃ x ∈ φ.vars, trueOn l x ≠ trueOn t x ∧ φ.eval (trueOn (flipIn l x)) = true ∧
      greedyStep φ t l = flipIn l x := by
  unfold greedyStep
  cases h : φ.vars.find? fun x =>
      (decide (x ∈ l) != decide (x ∈ t)) && evalOn φ (flipIn l x) with
  | none =>
    refine .inl ⟨rfl, fun x hx hne => ?_⟩
    have := List.find?_eq_none.1 h x hx
    have hne' : ¬(x ∈ l ↔ x ∈ t) := by simpa [trueOn] using hne
    simp only [evalOn_eq, Bool.and_eq_true, not_and, Bool.not_eq_true] at this
    exact this (by simpa using hne')
  | some x =>
    have h1 := List.find?_some h
    rw [Bool.and_eq_true] at h1
    exact .inr ⟨x, List.mem_of_find?_eq_some h, by simpa [trueOn] using h1.1, h1.2, rfl⟩

theorem flipStep_flipIn {φ : CNF ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ φ.vars)
    (h : φ.eval (trueOn (flipIn l x)) = true) : FlipStep φ (trueOn l) (trueOn (flipIn l x)) :=
  ⟨h, x, hx, trueOn_flipIn l x⟩

theorem flips_greedyStep (φ : CNF ℕ) (t l : List ℕ) :
    Flips φ (trueOn l) (trueOn (greedyStep φ t l)) := by
  rcases greedyStep_cases φ t l with ⟨h, -⟩ | ⟨x, hx, -, he, h⟩
  · rw [h]
  · rw [h]; exact .single (flipStep_flipIn hx he)

theorem differ_flipIn {φ : CNF ℕ} {t l : List ℕ} {x : ℕ} (hne : trueOn l x ≠ trueOn t x) :
    differ φ (flipIn l x) t = (differ φ l t).erase x := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp only [differ, trueOn_flipIn, Finset.mem_filter, Function.update_self, Finset.mem_erase]
    revert hne
    cases trueOn l y <;> cases trueOn t y <;> simp
  · simp [differ, trueOn_flipIn, hy]

/-- If the goal can be reached and is not reached yet, the greedy step makes progress. -/
theorem card_differ_greedyStep {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {t l : List ℕ}
    (hl : φ.eval (trueOn l) = true) (h : CanReach φ l t) :
    (differ φ (greedyStep φ t l) t).card ≤ (differ φ l t).card - 1 := by
  rcases greedyStep_cases φ t l with ⟨h', hstuck⟩ | ⟨x, hx, hne, -, h'⟩
  · suffices differ φ l t = ∅ by simp [h', this]
    obtain ⟨u, hu, hut⟩ := h
    rcases (Flips.differences hφ hl hu).cases_head with rfl | ⟨v, ⟨⟨hv, x, hx, rfl⟩, hd⟩, -⟩
    · simpa [differ, Finset.filter_eq_empty_iff] using hut
    · have hne := hd x (by simp)
      rw [hut x hx] at hne
      rw [← trueOn_flipIn, hstuck x hx hne] at hv
      cases hv
  · rw [h', differ_flipIn hne, Finset.card_erase_of_mem]
    simp [differ, hx, hne]

theorem canReach_of_flips {φ : CNF ℕ} {t l l' : List ℕ} (hl : φ.eval (trueOn l) = true)
    (h : Flips φ (trueOn l) (trueOn l')) (hr : CanReach φ l t) : CanReach φ l' t :=
  let ⟨u, hu, hut⟩ := hr
  ⟨u, (Flips.symm hl h).trans hu, hut⟩

theorem greedy_aux {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {t : List ℕ} (n : List ℕ) :
    ∀ l, φ.eval (trueOn l) = true →
      Flips φ (trueOn l) (trueOn (n.foldl (fun l _ => greedyStep φ t l) l)) ∧
      (CanReach φ l t →
        (differ φ (n.foldl (fun l _ => greedyStep φ t l) l) t).card ≤
          (differ φ l t).card - n.length) := by
  induction n with
  | nil => intro l _; exact ⟨.refl, fun _ => by simp⟩
  | cons a n ih =>
    intro l hl
    have h1 := flips_greedyStep φ t l
    obtain ⟨h2, h3⟩ := ih _ (Flips.eval h1 hl)
    refine ⟨h1.trans h2, fun hr => ?_⟩
    have h4 := h3 (canReach_of_flips hl h1 hr)
    have h5 := card_differ_greedyStep hφ hl hr
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- The greedy algorithm is correct. -/
theorem agree_greedy_iff {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 2) {t l : List ℕ}
    (hl : φ.eval (trueOn l) = true) : agree φ (greedy φ t l) t = true ↔ CanReach φ l t := by
  obtain ⟨h1, h2⟩ := greedy_aux hφ (t := t) φ.vars l hl
  constructor
  · intro h
    exact ⟨_, h1, agree_iff.1 h⟩
  · intro h
    rw [← differ_eq_empty, ← Finset.card_eq_zero]
    have h3 := h2 h
    have h4 : (differ φ l t).card ≤ φ.vars.length :=
      (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
    exact Nat.le_zero.1 (h3.trans (by omega))

/-! ### Polynomial time -/

/-- The decision procedure for 2-SAT Reconfiguration. -/
def decideReconfiguration (x : SatReconfigurationInstance) : Bool :=
  (x.formula.all fun c => decide (c.length ≤ 2)) && evalOn x.formula x.start &&
    evalOn x.formula x.goal && agree x.formula (greedy x.formula x.goal x.start) x.goal

theorem decideReconfiguration_iff (x : SatReconfigurationInstance) :
    x ∈ TwoSatReconfiguration ↔ decideReconfiguration x = true := by
  simp only [TwoSatReconfiguration, Set.mem_ofPred_eq, decideReconfiguration, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, evalOn_eq, and_assoc]
  refine and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun _ => ?_
  exact (agree_greedy_iff h1 h2).symm

@[fun_prop]
theorem computable_flipIn : ComputableInPolyTime (fun p : List ℕ × ℕ => flipIn p.1 p.2)
    (encProd (encList encNat) encNat) (encList encNat) := by
  polytime [flipIn]

@[fun_prop]
theorem computable_evalOn : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => evalOn p.1 p.2)
    (encProd encCNF (encList encNat)) encBool := by
  unfold evalOn encCNF; polytime

@[fun_prop]
theorem computable_vars : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars) encCNF (encList encNat) := by
  unfold CNF.vars encCNF; polytime

theorem computable_isTwoCNF :
    ComputableInPolyTime (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 2)) encCNF encBool := by
  unfold encCNF; polytime

theorem computable_agree :
    ComputableInPolyTime (fun p : (CNF ℕ × List ℕ) × List ℕ => agree p.1.1 p.1.2 p.2)
      (encProd (encProd encCNF (encList encNat)) (encList encNat)) encBool := by
  unfold agree; polytime

theorem computable_greedyStep :
    ComputableInPolyTime (fun p : (CNF ℕ × List ℕ) × List ℕ => greedyStep p.1.1 p.1.2 p.2)
      (encProd (encProd encCNF (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold greedyStep; polytime

theorem length_flipIn_le (l : List ℕ) (x : ℕ) : (encList encNat (flipIn l x)).length ≤
    (encList encNat l).length + (2 * (encNat x).length + 1) := by
  unfold flipIn
  split
  · have : (encList encNat (l.filter fun y => decide (y ≠ x))).length ≤ (encList encNat l).length := by
      simp only [length_encList]
      exact ((List.filter_sublist (l := l)).map _).sum_le_sum (by simp)
    omega
  · simp only [length_encList, List.map_cons, List.sum_cons]
    omega

theorem length_greedyStep_le (φ : CNF ℕ) (t l : List ℕ) :
    (encList encNat (greedyStep φ t l)).length ≤
      (encList encNat l).length + (encList encNat φ.vars).length := by
  rcases greedyStep_cases φ t l with ⟨h, -⟩ | ⟨x, hx, -, -, h⟩
  · rw [h]; omega
  · rw [h]
    refine (length_flipIn_le l x).trans (Nat.add_le_add_left ?_ _)
    rw [length_encList]
    exact List.single_le_sum (by simp) _ (List.mem_map.2 ⟨x, hx, rfl⟩)

theorem computable_greedy :
    ComputableInPolyTime (fun p : (CNF ℕ × List ℕ) × List ℕ => greedy p.1.1 p.1.2 p.2)
      (encProd (encProd encCNF (encList encNat)) (encList encNat)) (encList encNat) := by
  have hvars : ComputableInPolyTime (fun p : (CNF ℕ × List ℕ) × List ℕ => p.1.1.vars)
      (encProd (encProd encCNF (encList encNat)) (encList encNat)) (encList encNat) := by fun_prop
  have hinit : ComputableInPolyTime (fun p : (CNF ℕ × List ℕ) × List ℕ => p.2)
      (encProd (encProd encCNF (encList encNat)) (encList encNat)) (encList encNat) := by fun_prop
  have hargs : ComputableInPolyTime
      (fun q : (((CNF ℕ × List ℕ) × List ℕ) × List ℕ) × ℕ => (q.1.1.1, q.1.2))
      (encProd (encProd (encProd (encProd encCNF (encList encNat)) (encList encNat))
        (encList encNat)) encNat) (encProd (encProd encCNF (encList encNat)) (encList encNat)) := by
    fun_prop
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (step := fun (p : (CNF ℕ × List ℕ) × List ℕ) (l : List ℕ) (_ : ℕ) =>
      greedyStep p.1.1 p.1.2 l) hinit
    ⟨hvars, computable_greedyStep.comp hargs, inferInstance, inferInstance⟩
    ⟨hvars.polyBounded_length, fun p l _ _ => length_greedyStep_le _ _ _⟩

theorem computable_decideReconfiguration :
    ComputableInPolyTime decideReconfiguration encSatReconfiguration encBool := by
  have h1 := computable_isTwoCNF
  have h2 := computable_agree
  have h3 := computable_greedy
  unfold decideReconfiguration
  have h4 : ComputableInPolyTime (fun x : SatReconfigurationInstance =>
      greedy x.formula x.goal x.start) encSatReconfiguration (encList encNat) :=
    h3.comp (by polytime : ComputableInPolyTime
      (fun x : SatReconfigurationInstance => ((x.formula, x.goal), x.start)) encSatReconfiguration
      (encProd (encProd encCNF (encList encNat)) (encList encNat)))
  have h5 : ComputableInPolyTime (fun x : SatReconfigurationInstance =>
      agree x.formula (greedy x.formula x.goal x.start) x.goal) encSatReconfiguration encBool :=
    h2.comp ((ComputableInPolyTime.prod (by fun_prop) h4).prod (by fun_prop))
  have h6 : ComputableInPolyTime (fun x : SatReconfigurationInstance =>
      x.formula.all fun c => decide (c.length ≤ 2)) encSatReconfiguration encBool :=
    h1.comp (by fun_prop)
  polytime

/-- Theorem 4.5. -/
theorem reconfiguration_mem_P : TwoSatReconfiguration ∈ P encSatReconfiguration :=
  mem_P.2 ⟨_, computable_decideReconfiguration, decideReconfiguration_iff⟩

end Doors
