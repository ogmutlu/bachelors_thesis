import Doors.TwoSat.VariableFlip

/-!
# Placement problems with two options per object (thesis, Remarks 3.9 and 4.10)

Object `i` becomes the variable `i`, and every conflict between two options becomes a clause with two
literals.
-/

namespace Doors

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

variable {α : Type}

/-- The four combinations of options for two objects. -/
def optionPairs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

theorem mem_optionPairs (o : Bool × Bool) : o ∈ optionPairs := by
  obtain ⟨a, b⟩ := o; cases a <;> cases b <;> decide

/-- The clauses that forbid the conflicts between two objects with their positions. -/
def pairClauses (conflict : (α × Bool) × (α × Bool) → Bool) (p q : α × ℕ) : CNF ℕ :=
  (optionPairs.filter fun o =>
    !decide (p.2 = q.2) && conflict ((p.1, o.1), (q.1, o.2))).map
      fun o => [(p.2, !o.1), (q.2, !o.2)]

/-- The 2-SAT formula of a placement problem. The clauses `i ∨ ¬i` make every object a variable. -/
def toCNF (conflict : (α × Bool) × (α × Bool) → Bool) (D : List α) : CNF ℕ :=
  (List.range D.length).map (fun i => [(i, true), (i, false)]) ++
    D.zipIdx.flatMap fun p => D.zipIdx.flatMap fun q => pairClauses conflict p q

variable {conflict : (α × Bool) × (α × Bool) → Bool} {D : List α}

theorem mem_toCNF {c : Clause ℕ} : c ∈ toCNF conflict D ↔
    (∃ i < D.length, c = [(i, true), (i, false)]) ∨
      ∃ (i j : Fin D.length) (a b : Bool), i ≠ j ∧ conflict ((D.get i, a), (D.get j, b)) = true ∧
        c = [((i : ℕ), !a), ((j : ℕ), !b)] := by
  simp only [toCNF, pairClauses, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Prod.exists,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  refine or_congr ⟨fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩, fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩⟩ ?_
  constructor
  · rintro ⟨x, i, ⟨hi, hx⟩, y, j, ⟨hj, hy⟩, a, b, ⟨-, hij, h⟩, hc⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, a, b, by simpa using hij, by simpa [hx, hy] using h, hc.symm⟩
  · rintro ⟨i, j, a, b, hij, h, rfl⟩
    exact ⟨_, i, ⟨i.2, rfl⟩, _, j, ⟨j.2, rfl⟩, a, b,
      ⟨mem_optionPairs _, fun e => hij (Fin.ext e), h⟩, rfl⟩

theorem toCNF_isTwoCNF : ∀ c ∈ toCNF conflict D, c.length ≤ 2 := by
  intro c hc
  rcases mem_toCNF.1 hc with ⟨i, -, rfl⟩ | ⟨i, j, a, b, -, -, rfl⟩ <;> simp

theorem mem_vars_toCNF {v : ℕ} : v ∈ (toCNF conflict D).vars ↔ v < D.length := by
  rw [CNF.mem_vars]
  constructor
  · rintro ⟨c, hc, b, hv⟩
    rcases mem_toCNF.1 hc with ⟨i, hi, rfl⟩ | ⟨i, j, a, b, -, -, rfl⟩
    · simp at hv; omega
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [i.2, j.2]
  · intro hv
    exact ⟨_, mem_toCNF.2 (.inl ⟨v, hv, rfl⟩), true, by simp⟩

/-- The options chosen by an assignment. -/
def choice (D : List α) (s : ℕ → Bool) : Fin D.length → Bool := fun i => s i

theorem eval_toCNF {s : ℕ → Bool} :
    (toCNF conflict D).eval s = true ↔ TwoOptionLegal conflict D (choice D s) := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h i j hij
    by_contra hc
    have := h _ (mem_toCNF.2 (.inr ⟨i, j, _, _, hij, by simpa using hc, rfl⟩))
    simp [choice] at this
  · intro h c hc
    rcases mem_toCNF.1 hc with ⟨i, -, rfl⟩ | ⟨i, j, a, b, hij, hcf, rfl⟩
    · cases hs : s i <;> simp [hs]
    · have hl := h i j hij
      by_contra hne
      simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq, not_or] at hne
      have ha : s i = a := by revert hne; cases s i <;> cases a <;> simp
      have hb : s j = b := by revert hne; cases s j <;> cases b <;> simp
      rw [choice, choice, ha, hb, hcf] at hl
      cases hl

/-- Extend a choice of options to an assignment. -/
def extend (D : List α) (s : Fin D.length → Bool) : ℕ → Bool :=
  fun i => if h : i < D.length then s ⟨i, h⟩ else false

@[simp] theorem choice_extend (s : Fin D.length → Bool) : choice D (extend D s) = s := by
  funext i; simp [choice, extend]

theorem placement_iff : D ∈ TwoOptionPlacement conflict ↔ toCNF conflict D ∈ TwoSAT := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨toCNF_isTwoCNF, extend D s, eval_toCNF.2 (by simpa using hs)⟩
  · rintro ⟨-, s, hs⟩
    exact ⟨_, eval_toCNF.1 hs⟩

/-! ### Moves -/

theorem reaches_of_flips {s t : ℕ → Bool} (h : Flips (toCNF conflict D) s t) :
    Reaches (TwoOptionLegal conflict D) (choice D s) (choice D t) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨ht, x, hx, rfl⟩ := h
    refine ih.tail ⟨eval_toCNF.1 ht, ⟨x, mem_vars_toCNF.1 hx⟩, by simp [choice], fun j hj => ?_⟩
    have : (j : ℕ) ≠ x := fun e => hj (Fin.ext e)
    simp [choice, this]

theorem flips_of_reaches {s : ℕ → Bool} {q : Fin D.length → Bool}
    (h : Reaches (TwoOptionLegal conflict D) (choice D s) q) :
    ∃ t, Flips (toCNF conflict D) s t ∧ choice D t = q := by
  induction h with
  | refl => exact ⟨s, .refl, rfl⟩
  | @tail p q _ h ih =>
    obtain ⟨t, ht, rfl⟩ := ih
    obtain ⟨hq, i, hi, hj⟩ := h
    have hc : choice D (Function.update t i (!t i)) = q := by
      funext j
      by_cases hij : j = i
      · subst hij
        simp only [choice, Function.update_self]
        exact (Bool.eq_not_of_ne (Ne.symm hi)).symm
      · have : (j : ℕ) ≠ i := fun e => hij (Fin.ext e)
        rw [← hj j hij]
        simp [choice, this]
    exact ⟨_, ht.tail ⟨eval_toCNF.2 (hc ▸ hq), i, mem_vars_toCNF.2 i.2, rfl⟩, hc⟩

/-- The positions of `true` in a list. -/
def truePositions (l : List Bool) : List ℕ := (l.zipIdx.filter fun p => p.1).map fun p => p.2

theorem trueOn_truePositions (l : List Bool) (i : ℕ) : trueOn (truePositions l) i = l.getD i false := by
  rw [Bool.eq_iff_iff]
  simp only [trueOn, truePositions, decide_eq_true_eq, List.mem_map, List.mem_filter, Prod.exists,
    List.mem_zipIdx_iff_getElem?, exists_eq_right, List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp

theorem choice_truePositions (l : List Bool) :
    choice D (trueOn (truePositions l)) = readList l := by
  funext i; exact trueOn_truePositions l i

/-- The replacement problem becomes VariableFlip 2-SAT. -/
theorem replacement_iff {l : List Bool} {k : ℕ} : (D, l, k) ∈ TwoOptionReplacement conflict ↔
    l.length = D.length ∧
      (⟨toCNF conflict D, truePositions l, k⟩ : VariableFlipInstance) ∈ VariableFlipTwoSat := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hl, hk, s, hs, hne⟩
    rw [← choice_truePositions] at hl hs hne
    obtain ⟨t, ht, rfl⟩ := flips_of_reaches hs
    exact ⟨toCNF_isTwoCNF, eval_toCNF.2 hl, mem_vars_toCNF.2 hk, t, ht, hne⟩
  · rintro ⟨-, hl, hk, t, ht, hne⟩
    refine ⟨?_, mem_vars_toCNF.1 hk, choice D t, ?_, ?_⟩ <;>
      simp only [← choice_truePositions (D := D)]
    exacts [eval_toCNF.1 hl, reaches_of_flips ht, hne]

/-- Reaching a given placement becomes 2-SAT Reconfiguration. -/
theorem reconfiguration_iff {l l' : List Bool} :
    (TwoOptionLegal conflict D (readList l) ∧
      Reaches (TwoOptionLegal conflict D) (readList l) (readList l')) ↔
      (⟨toCNF conflict D, truePositions l, truePositions l'⟩ : SatReconfigurationInstance) ∈
        TwoSatReconfiguration := by
  simp only [← choice_truePositions (D := D)]
  constructor
  · rintro ⟨hl, hs⟩
    obtain ⟨t, ht, he⟩ := flips_of_reaches hs
    refine ⟨toCNF_isTwoCNF, eval_toCNF.2 hl, eval_toCNF.2 (hs.legal hl), t, ht, fun v hv => ?_⟩
    exact congrFun he ⟨v, mem_vars_toCNF.1 hv⟩
  · rintro ⟨-, hl, -, t, ht, he⟩
    refine ⟨eval_toCNF.1 hl, ?_⟩
    convert reaches_of_flips ht using 1
    funext i
    exact (he i (mem_vars_toCNF.2 i.2)).symm

/-! ### Polynomial time -/

variable {enc : α ↪ List Bool}

theorem computable_pairClauses (h : ComputableInPolyTime conflict
      (encProd (encProd enc encBool) (encProd enc encBool)) encBool) :
    ComputableInPolyTime (fun x : (α × ℕ) × (α × ℕ) => pairClauses conflict x.1 x.2)
      (encProd (encProd enc encNat) (encProd enc encNat)) encCNF := by
  have h0 : ComputableInPolyTime (fun _ : (α × ℕ) × (α × ℕ) => optionPairs)
      (encProd (encProd enc encNat) (encProd enc encNat)) (encList (encProd encBool encBool)) :=
    .const _
  unfold pairClauses encCNF
  exact .mapWithInput (.filterWithInput h0 (by polytime)) (by polytime)

theorem computable_toCNF (h : ComputableInPolyTime conflict
      (encProd (encProd enc encBool) (encProd enc encBool)) encBool) :
    ComputableInPolyTime (toCNF conflict) (encList enc) encCNF := by
  have hz : ComputableInPolyTime (fun D : List α => D.zipIdx) (encList enc)
      (encList (encProd enc encNat)) := by
    refine ComputableInPolyTime.reencodeList (.zipIdx enc) ?_
    exact (ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
  have hz' : ComputableInPolyTime (fun x : List α × (α × ℕ) => x.1.zipIdx)
      (encProd (encList enc) (encProd enc encNat)) (encList (encProd enc encNat)) :=
    hz.comp (.fst _ _)
  have hargs : ComputableInPolyTime (fun y : (List α × (α × ℕ)) × (α × ℕ) => (y.1.2, y.2))
      (encProd (encProd (encList enc) (encProd enc encNat)) (encProd enc encNat))
      (encProd (encProd enc encNat) (encProd enc encNat)) := by fun_prop
  have hin : ComputableInPolyTime (fun x : List α × (α × ℕ) =>
      x.1.zipIdx.flatMap fun q => pairClauses conflict x.2 q)
      (encProd (encList enc) (encProd enc encNat)) encCNF :=
    .flatMapWithInput hz' ((computable_pairClauses h).comp hargs)
  have hout : ComputableInPolyTime (fun D : List α =>
      D.zipIdx.flatMap fun p => D.zipIdx.flatMap fun q => pairClauses conflict p q)
      (encList enc) encCNF := .flatMapWithInput hz hin
  unfold toCNF encCNF at *; polytime

theorem computable_truePositions :
    ComputableInPolyTime truePositions (encList encBool) (encList encNat) := by
  unfold truePositions; polytime

/-- Remark 3.9. -/
theorem placement_mem_P (h : ComputableInPolyTime conflict
      (encProd (encProd enc encBool) (encProd enc encBool)) encBool) :
    TwoOptionPlacement conflict ∈ P (encList enc) :=
  let ⟨_, hs, hsat⟩ := exists_twoSat_decider
  mem_P.2 ⟨_, hs.comp (computable_toCNF h), fun _ => placement_iff.trans (hsat _)⟩

/-- Remark 4.10. -/
theorem replacement_mem_P (h : ComputableInPolyTime conflict
      (encProd (encProd enc encBool) (encProd enc encBool)) encBool) :
    TwoOptionReplacement conflict ∈ P (encProd (encList enc) (encProd (encList encBool) encNat)) := by
  obtain ⟨f, hf, hfs⟩ := mem_P.1 variableFlip_mem_P
  have h1 := computable_toCNF h
  have h2 := computable_truePositions
  have h3 : ComputableInPolyTime (fun x : List α × List Bool × ℕ =>
      (⟨toCNF conflict x.1, truePositions x.2.1, x.2.2⟩ : VariableFlipInstance))
      (encProd (encList enc) (encProd (encList encBool) encNat)) encVariableFlip := by polytime
  have h4 := hf.comp h3
  refine mem_P.2 ⟨fun x => decide (x.2.1.length = x.1.length) &&
    f ⟨toCNF conflict x.1, truePositions x.2.1, x.2.2⟩, by polytime, fun x => ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq, ← hfs]
  exact replacement_iff

end Doors
