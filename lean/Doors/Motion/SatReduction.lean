import Doors.Motion.SatComplete
import Doors.TwoSat.Reconfiguration
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Motion planning with doors is NP-hard
-/

namespace Doors.Motion

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Legality of the push version -/

theorem region_subset {d : Door} {e : Cell} {b : Border} (h : OpensInto d e b) {v : Plane}
    (hv : v ∈ doorRegion .squared d.toThreshold d.toOrientation) :
    (e.1 : ℝ) ≤ v.1 ∧ v.1 ≤ e.1 + 1 ∧ (e.2 : ℝ) ≤ v.2 ∧ v.2 ≤ e.2 + 1 := by
  obtain ⟨⟨s, t⟩, ⟨h1, h2, h3, h4⟩, rfl⟩ := hv
  simp only at h1 h2 h3 h4
  cases h with
  | right x y h => cases h <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, Threshold.along,
      Threshold.across, toPlane] <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  | left x y h => cases h <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, Threshold.along,
      Threshold.across, toPlane] <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  | up x y h => cases h <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, Threshold.along,
      Threshold.across, toPlane] <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  | down x y h => cases h <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, Threshold.along,
      Threshold.across, toPlane] <;> refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem gridFloor_legal {W H : ℕ} {K : Pos → Kind} {s g : Pos} (hu : ∀ T, K T ∈ usedKinds) :
    (gridFloor .push W H K s g).LegalSquared := by
  intro i j hij
  have hne : (gridFloor .push W H K s g).doors.get i ≠ (gridFloor .push W H K s g).doors.get j := fun e =>
    hij ((List.nodup_iff_injective_get.1 (List.Nodup.of_map _ (thresholds_nodup hu))) e)
  obtain ⟨e, b, e', b', h1, h2, h3⟩ := opening_far hu (List.get_mem _ _) (List.get_mem _ _) hne
  rintro ⟨v, hv, hv'⟩
  obtain ⟨a1, a2, a3, a4⟩ := region_subset h1 hv
  obtain ⟨b1, b2, b3, b4⟩ := region_subset h2 hv'
  rcases h3 with h | h | h | h <;> have := (Nat.cast_lt (α := ℝ)).2 h <;> push_cast at this <;> linarith

/-! ### The reduction -/

/-- The value `b` of the variable with the number `j` satisfies the clause `i`. -/
def markOf (φ : CNF ℕ) (i j : ℕ) (b : Bool) : Bool :=
  (φ.getD i []).any fun p => decide (φ.vars.idxOf p.1 = j) && (p.2 == b)

/-- The number of variables, and one more. -/
def width (φ : CNF ℕ) : ℕ := φ.vars.length + 1

/-- The tiles for a formula. -/
def tileOf (φ : CNF ℕ) : Pos → Kind := satKind (width φ) φ.length (markOf φ)

/-- **The floor for a formula.** -/
def satFloor (md : Mode) (φ : CNF ℕ) : Floor :=
  gridFloor md (9 * width φ + 1) (6 * φ.length + 2) (tileOf φ) (0, 6 * φ.length + 1) (9 * width φ, 0)

theorem marks_iff (φ : CNF ℕ) :
    (∃ b : ℕ → Bool, ∀ i < φ.length, ∃ j < width φ, markOf φ i j (b j) = true) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨b, h⟩
    refine ⟨fun v => b (φ.vars.idxOf v), ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    obtain ⟨j, -, h1⟩ := h i hi
    rw [markOf, List.getD_eq_getElem _ _ hi, List.any_eq_true] at h1
    obtain ⟨⟨v, σ⟩, h2, h3⟩ := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
    rw [Clause.eval_eq_true_iff]
    exact ⟨_, h2, by simp only [h3.1, h3.2]⟩
  · rintro ⟨τ, hτ⟩
    rw [CNF.eval_eq_true_iff] at hτ
    refine ⟨fun j => τ (φ.vars.getD j 0), fun i hi => ?_⟩
    have h1 := hτ _ (List.getElem_mem hi)
    rw [Clause.eval_eq_true_iff] at h1
    obtain ⟨⟨v, σ⟩, h2, h3⟩ := h1
    have hv : v ∈ φ.vars := by
      simp only [CNF.vars, List.mem_map, List.mem_flatten]
      exact ⟨_, ⟨_, List.getElem_mem hi, h2⟩, rfl⟩
    have h4 := List.idxOf_lt_length_iff.2 hv
    refine ⟨φ.vars.idxOf v, by unfold width; omega, ?_⟩
    rw [markOf, List.getD_eq_getElem _ _ hi, List.any_eq_true]
    refine ⟨_, h2, ?_⟩
    simp only at h3
    simp only [decide_true, Bool.true_and, List.getD_eq_getElem _ _ h4, List.getElem_idxOf, h3, beq_self_eq_true]

theorem width_pos (φ : CNF ℕ) : 0 < width φ := Nat.succ_pos _

theorem satFloor_iff (md : Mode) (φ : CNF ℕ) : (satFloor md φ).Solvable (acts md) ↔ φ.Satisfiable :=
  (solvable_iff md (width_pos φ)).trans (marks_iff φ)

theorem satFloor_valid (md : Mode) (φ : CNF ℕ) : (satFloor md φ).Valid :=
  gridFloor_valid (satLayout (width_pos φ) _)

theorem satFloor_legal (φ : CNF ℕ) : (satFloor .push φ).LegalSquared := gridFloor_legal (satLayout (width_pos φ) _).used

/-! ### Polynomial time -/

/-- Encoding of the tiles. -/
noncomputable def encKind : Kind ↪ List Bool :=
  ((Fintype.equivFin Kind).toEmbedding.trans Fin.valEmbedding).trans encNat

/-- Encoding of a formula with a position. -/
abbrev encAt : CNF ℕ × (ℕ × ℕ) ↪ List Bool := encProd encCNF (encProd encNat encNat)

/-- Encoding of small numbers. -/
def encSmall (k : ℕ) : Fin k ↪ List Bool := Fin.valEmbedding.trans encNat

theorem computable_mod9 : ComputableInPolyTime (fun u : ℕ => (⟨u % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9)) encNat (encSmall 9) := by
  have h : ComputableInPolyTime (fun u : ℕ => u % 9) encNat encNat := by polytime
  exact h.of_enc_eq fun _ => rfl

theorem computable_mod6 : ComputableInPolyTime (fun u : ℕ => (⟨u % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6)) encNat (encSmall 6) := by
  have h : ComputableInPolyTime (fun u : ℕ => u % 6) encNat encNat := by polytime
  exact h.of_enc_eq fun _ => rfl

theorem computable_width : ComputableInPolyTime width encCNF encNat := by
  have h : ComputableInPolyTime (fun l : List ℕ => l.length + 1) (encList encNat) encNat := by polytime
  exact h.comp computable_vars

theorem computable_clauses : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encNat :=
  ComputableInPolyTime.unary_to_binary.comp (.length_list (encList (encProd encNat encBool)))

theorem computable_markOf (b : Bool) : ComputableInPolyTime (fun x : CNF ℕ × (ℕ × ℕ) => markOf x.1 x.2.1 x.2.2 b)
    encAt encBool := by
  have t : ComputableInPolyTime (fun x : (List ℕ × ℕ) × (ℕ × Bool) => decide (x.1.1.idxOf x.2.1 = x.1.2) && (x.2.2 == b))
      (encProd (encProd (encList encNat) encNat) (encProd encNat encBool)) encBool := by
    have a : ComputableInPolyTime (fun x : Bool × Bool => x.1 && (x.2 == b)) (encProd encBool encBool) encBool := .of_finite _
    have e : ComputableInPolyTime (fun x : (List ℕ × ℕ) × (ℕ × Bool) => decide (x.1.1.idxOf x.2.1 = x.1.2))
        (encProd (encProd (encList encNat) encNat) (encProd encNat encBool)) encBool := by
      have i : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.idxOf x.2) (encProd (encList encNat) encNat) encUnary := by
        polytime
      have q : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 = x.2)) (encProd encNat encNat) encBool := by polytime
      exact q.comp ((ComputableInPolyTime.unary_to_binary.comp (i.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod
        ((ComputableInPolyTime.fst _ _).comp (.snd _ _))))).prod ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
    exact a.comp (e.prod ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
  have g : ComputableInPolyTime (fun x : CNF ℕ × ℕ => x.1.getD x.2 [])
      (encProd encCNF encNat) (encList (encProd encNat encBool)) := by unfold encCNF; polytime
  have p : ComputableInPolyTime (fun x : CNF ℕ × (ℕ × ℕ) => (x.1.vars, x.2.2)) encAt (encProd (encList encNat) encNat) :=
    (computable_vars.comp (.fst _ _)).prod ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  exact ComputableInPolyTime.anyWith t p (g.comp ((ComputableInPolyTime.fst _ _).prod
    ((ComputableInPolyTime.fst _ _).comp (.snd _ _))))

theorem computable_tileOf : ComputableInPolyTime (fun x : CNF ℕ × (ℕ × ℕ) => tileOf x.1 x.2) encAt encKind := by
  have q : ComputableInPolyTime (fun x : CNF ℕ × (ℕ × ℕ) => ((width x.1, x.1.length), x.2)) encAt
      (encProd (encProd encNat encNat) (encProd encNat encNat)) :=
    ((computable_width.comp (.fst _ _)).prod (computable_clauses.comp (.fst _ _))).prod (.snd _ _)
  have c1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => decide (x.1.1 < x.2.1 / 9 ∨
      (x.2.1 / 9 = x.1.1 ∧ x.2.1 % 9 ≠ 0) ∨ 6 * x.1.2 + 1 < x.2.2)) (encProd (encProd encNat encNat) (encProd encNat encNat))
      encBool := by
    have a1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 / 9)
        (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat := by polytime
    have a2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 % 9)
        (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat := by polytime
    have a3 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => 6 * x.1.2 + 1)
        (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat := by polytime
    have a4 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => decide (x.1.1.1 < x.1.2.1 ∨
        (x.1.2.1 = x.1.1.1 ∧ x.1.2.2 ≠ 0) ∨ x.2.1 < x.2.2))
        (encProd (encProd (encProd encNat encNat) (encProd encNat encNat)) (encProd encNat encNat)) encBool := by polytime
    have a5 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => ((x.1, (x.2.1 / 9, x.2.1 % 9)), (6 * x.1.2 + 1, x.2.2)))
        (encProd (encProd encNat encNat) (encProd encNat encNat))
        (encProd (encProd (encProd encNat encNat) (encProd encNat encNat)) (encProd encNat encNat)) :=
      ((ComputableInPolyTime.fst _ _).prod (a1.prod a2)).prod (a3.prod ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
    exact a4.comp a5
  have c2 : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.2 = 0)) (encProd encNat encNat) encBool := by polytime
  have c3 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => decide (x.2.2 = 6 * x.1.2 + 1))
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encBool := by polytime
  have f0 : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 / 9 = 0)) (encProd encNat encNat) encBool := by polytime
  have f1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => decide (x.2.1 / 9 = x.1.1))
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encBool := by polytime
  have col : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 / 9) (encProd encNat encNat) encNat := by polytime
  have row : ComputableInPolyTime (fun x : ℕ × ℕ => (x.2 - 1) / 6) (encProd encNat encNat) encNat := by polytime
  have pr : ComputableInPolyTime (fun x : ℕ × ℕ => x.2 - 1) (encProd encNat encNat) encNat := by polytime
  have xy : ComputableInPolyTime (fun x : CNF ℕ × (ℕ × ℕ) => x.2) encAt (encProd encNat encNat) := .snd _ _
  have u9 : ComputableInPolyTime (fun x : CNF ℕ × (ℕ × ℕ) => (⟨x.2.1 % 9, Nat.mod_lt _ (by omega)⟩ : Fin 9)) encAt
      (encSmall 9) := computable_mod9.comp ((ComputableInPolyTime.fst _ _).comp xy)
  have v6 : ComputableInPolyTime (fun x : CNF ℕ × (ℕ × ℕ) => (⟨(x.2.2 - 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6)) encAt
      (encSmall 6) := computable_mod6.comp (pr.comp xy)
  have mk (b : Bool) : ComputableInPolyTime (fun x : CNF ℕ × (ℕ × ℕ) => markOf x.1 ((x.2.2 - 1) / 6) (x.2.1 / 9) b) encAt
      encBool := (computable_markOf b).comp ((ComputableInPolyTime.fst _ _).prod ((row.comp xy).prod (col.comp xy)))
  have k1 : ComputableInPolyTime (fun x : Bool × Fin 9 => botKind x.1 x.2) (encProd encBool (encSmall 9)) encKind :=
    .of_finite _
  have k2 : ComputableInPolyTime (fun x : Bool × Fin 9 => topKind x.1 x.2) (encProd encBool (encSmall 9)) encKind :=
    .of_finite _
  have k3 : ComputableInPolyTime (fun x : ((Bool × Bool) × (Bool × Bool)) × (Fin 9 × Fin 6) =>
      rowKind x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
      (encProd (encProd (encProd encBool encBool) (encProd encBool encBool)) (encProd (encSmall 9) (encSmall 6))) encKind :=
    .of_finite _
  have r := (c1.comp q).ite (.const .blank) ((c2.comp xy).ite (k1.comp ((f1.comp q).prod u9))
    ((c3.comp q).ite (k2.comp ((f0.comp xy).prod u9))
      (k3.comp ((((f0.comp xy).prod (f1.comp q)).prod ((mk true).prod (mk false))).prod (u9.prod v6)))))
  refine (congrArg (fun f => ComputableInPolyTime f encAt encKind) (funext fun x => ?_)).mpr r
  simp only [tileOf, satKind, Function.comp_apply, decide_eq_true_eq]

theorem computable_positions : ComputableInPolyTime (fun φ : CNF ℕ => positions (9 * width φ + 1) (6 * φ.length + 2))
    encCNF (encList (encProd encNat encNat)) := by
  have w : ComputableInPolyTime (fun l : List ℕ => 9 * (l.length + 1) + 1) (encList encNat) encUnary := by polytime
  have h : ComputableInPolyTime (fun l : CNF ℕ => 6 * l.length + 2) encCNF encUnary := by unfold encCNF; polytime
  have rw' := ComputableInPolyTime.range_binary.comp (w.comp computable_vars)
  have rh := ComputableInPolyTime.range_binary.comp h
  exact ComputableInPolyTime.flatMapWithInput rw' (ComputableInPolyTime.mapWithInput (rh.comp (.fst _ _))
    (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _)))

theorem computable_shiftBorder : ComputableInPolyTime (fun x : (ℕ × ℕ) × Border => shiftBorder x.1 x.2)
    (encProd (encProd encNat encNat) encBorder) encBorder := by
  have f : ComputableInPolyTime (fun x : ℕ × ℕ => 7 * x.1 + x.2) (encProd encNat encNat) encNat := by polytime
  have v : ComputableInPolyTime (fun b : Border => b.vertical) encBorder encBool := by polytime
  have x : ComputableInPolyTime (fun b : Border => b.x) encBorder encNat := by polytime
  have y : ComputableInPolyTime (fun b : Border => b.y) encBorder encNat := by polytime
  have T := ComputableInPolyTime.fst (encProd encNat encNat) encBorder
  have B := ComputableInPolyTime.snd (encProd encNat encNat) encBorder
  exact encBorder_mk_polyTime (v.comp B) (f.comp (((ComputableInPolyTime.fst _ _).comp T).prod (x.comp B)))
    (f.comp (((ComputableInPolyTime.snd _ _).comp T).prod (y.comp B)))

theorem computable_shiftDoor : ComputableInPolyTime (fun x : (ℕ × ℕ) × Door => shiftDoor x.1 x.2)
    (encProd (encProd encNat encNat) encDoor) encDoor := by
  have b : ComputableInPolyTime (fun d : Door => d.border) encDoor encBorder := by polytime
  have s : ComputableInPolyTime (fun d : Door => d.side) encDoor encBool := by polytime
  have h : ComputableInPolyTime (fun d : Door => d.hinge) encDoor encBool := by polytime
  exact encDoor_mk_polyTime (computable_shiftBorder.comp ((ComputableInPolyTime.fst _ _).prod (b.comp (.snd _ _))))
    (s.comp (.snd _ _)) (h.comp (.snd _ _))

theorem computable_satFloor (md : Mode) : ComputableInPolyTime (satFloor md) encCNF encFloor := by
  have kd : ComputableInPolyTime (fun k : Kind => k.doors md) encKind (encList encDoor) := .of_finite _
  have kw : ComputableInPolyTime (fun k : Kind => k.walls md) encKind (encList encBorder) := .of_finite _
  have d : ComputableInPolyTime (fun φ : CNF ℕ => (positions (9 * width φ + 1) (6 * φ.length + 2)).flatMap fun T =>
      ((tileOf φ T).doors md).map (shiftDoor T)) encCNF (encList encDoor) :=
    ComputableInPolyTime.flatMapWithInput computable_positions (ComputableInPolyTime.mapWithInput
      (kd.comp computable_tileOf) (computable_shiftDoor.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))))
  have w : ComputableInPolyTime (fun φ : CNF ℕ => (positions (9 * width φ + 1) (6 * φ.length + 2)).flatMap fun T =>
      ((tileOf φ T).walls md).map (shiftBorder T)) encCNF (encList encBorder) :=
    ComputableInPolyTime.flatMapWithInput computable_positions (ComputableInPolyTime.mapWithInput
      (kw.comp computable_tileOf) (computable_shiftBorder.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))))
  have s : ComputableInPolyTime (fun m : ℕ => ((3, 7 * (6 * m + 1) + 3) : ℕ × ℕ)) encNat encPoint := by polytime
  have g : ComputableInPolyTime (fun n : ℕ => ((7 * (9 * n) + 3, 3) : ℕ × ℕ)) encNat encPoint := by polytime
  refine (congrArg (fun f => ComputableInPolyTime f encCNF encFloor) (funext fun φ => ?_)).mpr
    (encFloor_mk_polyTime d w (s.comp computable_clauses) (g.comp computable_width))
  simp [satFloor, gridFloor, shiftCell]

/-! ### Hardness -/

theorem pushOpenDoors_hard : NPHard encFloor PushOpenDoors :=
  (CookLevin.SAT_npHard).trans ⟨satFloor .push, computable_satFloor .push, fun φ =>
    ⟨fun h => ⟨satFloor_valid _ _, (satFloor_iff .push φ).2 h⟩, fun h => (satFloor_iff .push φ).1 h.2⟩⟩

theorem pushOpenDoors_legal_hard : NPHard encFloor {F | F ∈ PushOpenDoors ∧ F.LegalSquared} :=
  (CookLevin.SAT_npHard).trans ⟨satFloor .push, computable_satFloor .push, fun φ =>
    ⟨fun h => ⟨⟨satFloor_valid _ _, (satFloor_iff .push φ).2 h⟩, satFloor_legal φ⟩, fun h => (satFloor_iff .push φ).1 h.1.2⟩⟩

theorem pushPullOpenDoors_hard : NPHard encFloor PushPullOpenDoors :=
  (CookLevin.SAT_npHard).trans ⟨satFloor .both, computable_satFloor .both, fun φ =>
    ⟨fun h => ⟨satFloor_valid _ _, (satFloor_iff .both φ).2 h⟩, fun h => (satFloor_iff .both φ).1 h.2⟩⟩

theorem pullOpenDoors_hard : NPHard encFloor PullOpenDoors :=
  (CookLevin.SAT_npHard).trans ⟨satFloor .pull, computable_satFloor .pull, fun φ =>
    ⟨fun h => ⟨satFloor_valid _ _, (satFloor_iff .pull φ).2 h⟩, fun h => (satFloor_iff .pull φ).1 h.2⟩⟩

end Doors.Motion
