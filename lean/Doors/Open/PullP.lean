import Doors.Open.PullLegal
import Doors.TwoSat.VariableFlip
import Doors.Circular.PolyTime
import CslibFrontier.Computability.Complexity.Classes.P.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

/-!
# Pull-Open-Doors with a legal placement is in P

Reachability in the directed graph of `Doors.Open.PullLegal` is written as a 2-SAT formula: the start is
reached, whatever an arc leads to is reached, and the target is not.
-/

namespace Doors.Motion

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Reachability as a 2-SAT formula -/

/-- The number of a cell. -/
def code (c : Cell) : ℕ := Nat.pair c.1 c.2

theorem code_inj {c c' : Cell} (h : code c = code c') : c = c' := by
  have := Nat.pair_eq_pair.1 h
  exact Prod.ext this.1 this.2

/-- The formula for the arcs `A`. -/
def reachCNF (A : List (Cell × Cell)) (s t : Cell) : CNF ℕ :=
  [(code s, true)] :: [(code t, false)] :: A.map fun p => [(code p.1, false), (code p.2, true)]

theorem reachCNF_iff {A : List (Cell × Cell)} {s t : Cell} :
    reachCNF A s t ∈ TwoSAT ↔ ¬ Relation.ReflTransGen (fun c c' => (c, c') ∈ A) s t := by
  rw [mem_TwoSAT]
  constructor
  · rintro ⟨-, τ, hτ⟩ h
    rw [CNF.eval_eq_true_iff] at hτ
    have h1 : τ (code s) = true := by simpa using hτ _ List.mem_cons_self
    have h2 : τ (code t) = false := by simpa using hτ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 : ∀ c, Relation.ReflTransGen (fun c c' => (c, c') ∈ A) s c → τ (code c) = true := by
      intro c hc
      induction hc with
      | refl => exact h1
      | @tail c c' _ hs ih =>
        have := hτ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hs, rfl⟩)))
        simpa [ih] using this
    rw [h3 t h] at h2; exact absurd h2 (by simp)
  · intro h
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [reachCNF, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | rfl | ⟨p, -, rfl⟩ <;> simp
    · classical
      obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → Bool, ∀ c, τ (code c) = true ↔ Relation.ReflTransGen (fun c c' => (c, c') ∈ A) s c :=
        ⟨fun v => decide (∃ c, code c = v ∧ Relation.ReflTransGen (fun c c' => (c, c') ∈ A) s c), fun c => by
          rw [decide_eq_true_eq]
          exact ⟨fun ⟨c', e, h⟩ => code_inj e ▸ h, fun h => ⟨c, rfl, h⟩⟩⟩
      refine ⟨τ, ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc
      simp only [reachCNF, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | rfl | ⟨⟨p, q⟩, hp, rfl⟩
      · simp [(hτ s).2 .refl]
      · simp [Bool.eq_false_iff.2 fun e => h ((hτ t).1 e)]
      · by_cases hr : Relation.ReflTransGen (fun c c' => (c, c') ∈ A) s p
        · simp [(hτ q).2 (hr.tail hp)]
        · simp [Bool.eq_false_iff.2 fun e => hr ((hτ p).1 e)]

/-! ### The arcs of a floor -/

/-- The cells to consider. They include all cells of the enclosing box. -/
def cells (W : List Border) : List Cell := W.flatMap fun a => W.map fun b => (a.x, b.y)

/-- Test for a door that does not block an arc. -/
def passT (x : (Cell × Border) × Door) : Bool :=
  !decide (x.2.border = x.1.2) || (openings x.2).any fun o => decide (o.1 = x.1.1)

/-- Test for an arc. -/
def arcT (x : Floor × (Cell × Border)) : Bool :=
  !decide (x.2.2 ∈ x.1.walls) && x.1.doors.all fun d => passT (x.2, d)

/-- The arcs out of a cell. -/
def arcsOf (x : Floor × Cell) : List (Cell × Cell) :=
  ((nbrs x.2).filter fun n => arcT (x.1, (x.2, n.1))).map fun n => (x.2, n.2)

/-- All arcs. -/
def arcs (F : Floor) : List (Cell × Cell) := (cells F.walls).flatMap fun c => arcsOf (F, c)

theorem mem_arcs {F : Floor} {c c' : Cell} : (c, c') ∈ arcs F ↔ c ∈ cells F.walls ∧ Arc F c c' := by
  have h1 : ∀ c b, arcT (F, (c, b)) = true ↔ b ∉ F.walls ∧ ∀ d ∈ F.doors, d.border = b → ∃ b', OpensInto d c b' := by
    intro c b
    simp only [arcT, passT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true,
      List.any_eq_true, decide_eq_true_eq]
    refine and_congr_right fun _ => forall₂_congr fun d _ => ?_
    constructor
    · rintro (h | ⟨⟨c1, b1⟩, h2, h3⟩) e
      · exact absurd e h
      · obtain rfl : c1 = c := h3
        exact ⟨b1, mem_openings.1 h2⟩
    · intro h
      by_cases e : d.border = b
      · obtain ⟨b', h⟩ := h e
        exact .inr ⟨(c, b'), mem_openings.2 h, rfl⟩
      · exact .inl e
  simp only [arcs, arcsOf, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, Prod.exists, Arc]
  constructor
  · rintro ⟨x, y, hc, b, x', y', ⟨h2, h3⟩, rfl, rfl⟩
    exact ⟨hc, b, mem_nbrs.1 h2, (h1 _ _).1 h3⟩
  · rintro ⟨hc, b, h2, h3⟩
    exact ⟨c.1, c.2, hc, b, c'.1, c'.2, ⟨mem_nbrs.2 h2, (h1 _ _).2 h3⟩, rfl, rfl⟩

theorem mem_cells {F : Floor} {B : (ℕ × ℕ) × (ℕ × ℕ)} (h : BoxOk F B) {c : Cell} (hc : InBoxCell B c) : c ∈ cells F.walls := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  exact List.mem_flatMap.2 ⟨_, (h.2.2.1 c.1 c1 c2).1, List.mem_map.2 ⟨_, (h.2.2.2.1 c.2 c3 c4).1, rfl⟩⟩

theorem reach_arcs {F : Floor} (hE : F.Enclosed) (c : Cell) :
    Relation.ReflTransGen (fun c c' => (c, c') ∈ arcs F) F.start c ↔ Relation.ReflTransGen (Arc F) F.start c := by
  obtain ⟨B, hB⟩ := enclosed_iff.1 hE
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (mem_arcs.1 hs).2
  · intro h
    have key : Relation.ReflTransGen (fun c c' => (c, c') ∈ arcs F) F.start c ∧ InBoxCell B c := by
      induction h with
      | refl => exact ⟨.refl, hB.2.2.2.2.2.2 F.start (by simp)⟩
      | tail _ hs ih =>
        obtain ⟨b, h1, h2, -⟩ := id hs
        exact ⟨ih.1.tail (mem_arcs.2 ⟨mem_cells hB ih.2, hs⟩), hB.stay ih.2 h1 h2⟩
    exact key.1

/-! ### The other tests -/

/-- Test for the enclosing box: its sides are given by three of the walls. -/
def enclosedT (F : Floor) : Bool :=
  F.walls.any fun a => F.walls.any fun b => F.walls.any fun c => boxT (F, ((a.x, a.y), (b.x, c.y)))

theorem enclosedT_iff {F : Floor} : enclosedT F = true ↔ F.Enclosed := by
  simp only [enclosedT, List.any_eq_true, boxT_iff, enclosed_iff]
  constructor
  · rintro ⟨a, -, b, -, c, -, h⟩; exact ⟨_, h⟩
  · rintro ⟨B, h⟩
    exact ⟨_, (h.2.2.1 B.1.1 le_rfl h.1).1, _, (h.2.2.2.1 B.1.2 le_rfl h.2.1).2, _, (h.2.2.1 B.1.1 le_rfl h.1).2, h⟩

/-- Test for two doors that need the same border. -/
def clashT (x : Door × Door) : Bool :=
  (openings x.1).any fun o => decide (x.2.border = o.2) || (openings x.2).any fun o' => decide (o'.2 = o.2)

/-- Test for `Floor.Apart`. -/
def apartT (D : List Door) : Bool := D.all fun d => D.all fun d' => decide (d = d') || !clashT (d, d')

theorem apartT_iff {F : Floor} : apartT F.doors = true ↔ F.Apart := by
  have h1 : ∀ d d', clashT (d, d') = true ↔ ∃ e b, OpensInto d e b ∧ (d'.border = b ∨ ∃ e', OpensInto d' e' b) := by
    intro d d'
    simp only [clashT, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨e, b⟩, h1, h2 | ⟨⟨e', b'⟩, h2, h3⟩⟩
      · exact ⟨e, b, mem_openings.1 h1, .inl h2⟩
      · obtain rfl : b' = b := h3
        exact ⟨e, b', mem_openings.1 h1, .inr ⟨e', mem_openings.1 h2⟩⟩
    · rintro ⟨e, b, h1, h2 | ⟨e', h2⟩⟩
      · exact ⟨(e, b), mem_openings.2 h1, .inl h2⟩
      · exact ⟨(e, b), mem_openings.2 h1, .inr ⟨(e', b), mem_openings.2 h2, rfl⟩⟩
  simp only [apartT, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, h1, Floor.Apart]
  constructor
  · intro h d hd d' hd' hne e b ho
    have := (h d hd d' hd').resolve_left hne
    exact ⟨fun e' => this ⟨e, b, ho, .inl e'⟩, fun e' ho' => this ⟨e, b, ho, .inr ⟨e', ho'⟩⟩⟩
  · intro h d hd d' hd'
    by_cases hne : d = d'
    · exact .inl hne
    · refine .inr ?_
      rintro ⟨e, b, ho, h2 | ⟨e', h2⟩⟩
      · exact (h d hd d' hd' hne e b ho).1 h2
      · exact (h d hd d' hd' hne e b ho).2 e' h2

/-! ### Polynomial time -/

/-- Encoding of arcs. -/
abbrev encArc : Cell × Cell ↪ List Bool := encProd encPoint encPoint

theorem computable_cells : ComputableInPolyTime cells (encList encBorder) (encList encPoint) := by
  have p : ComputableInPolyTime (fun x : (List Border × Border) × Border => (x.1.2.x, x.2.y))
      (encProd (encProd (encList encBorder) encBorder) encBorder) encPoint := by polytime
  exact ComputableInPolyTime.flatMapWithInput .id' (ComputableInPolyTime.mapWithInput (.fst _ _) p)

theorem computable_passT : ComputableInPolyTime passT (encProd (encProd encPoint encBorder) encDoor) encBool := by
  have a := computable_eqBorder.comp ((computable_border.comp (.snd (encProd encPoint encBorder) encDoor)).prod
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
  have t : ComputableInPolyTime (fun x : Cell × (Cell × Border) => decide (x.2.1 = x.1))
      (encProd encPoint (encProd encPoint encBorder)) encBool :=
    computable_eqCell.comp (((ComputableInPolyTime.fst _ _).comp (.snd _ _)).prod (.fst _ _))
  have b : ComputableInPolyTime (fun x : (Cell × Border) × Door => (openings x.2).any fun o => decide (o.1 = x.1.1))
      (encProd (encProd encPoint encBorder) encDoor) encBool :=
    ComputableInPolyTime.anyWith t ((ComputableInPolyTime.fst _ _).comp (.fst _ _)) (computable_openings.comp (.snd _ _))
  exact computable_or.comp ((computable_not.comp a).prod b)

theorem computable_arcT : ComputableInPolyTime arcT (encProd encFloor (encProd encPoint encBorder)) encBool := by
  have F := ComputableInPolyTime.fst encFloor (encProd encPoint encBorder)
  have m : ComputableInPolyTime (fun x : Floor × (Cell × Border) => decide (x.2.2 ∈ x.1.walls))
      (encProd encFloor (encProd encPoint encBorder)) encBool :=
    .decide_mem (computable_walls.comp F) ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have a : ComputableInPolyTime (fun x : Floor × (Cell × Border) => x.1.doors.all fun d => passT (x.2, d))
      (encProd encFloor (encProd encPoint encBorder)) encBool :=
    ComputableInPolyTime.allWith computable_passT (.snd _ _) (computable_doors.comp F)
  exact computable_and.comp ((computable_not.comp m).prod a)

theorem computable_arcsOf : ComputableInPolyTime arcsOf (encProd encFloor encPoint) (encList encArc) := by
  have n : ComputableInPolyTime (fun x : Floor × Cell => nbrs x.2) (encProd encFloor encPoint)
      (encList (encProd encBorder encPoint)) := computable_nbrs.comp (.snd _ _)
  have x := ComputableInPolyTime.fst (encProd encFloor encPoint) (encProd encBorder encPoint)
  have y := ComputableInPolyTime.snd (encProd encFloor encPoint) (encProd encBorder encPoint)
  have t : ComputableInPolyTime (fun p : (Floor × Cell) × (Border × Cell) => arcT (p.1.1, (p.1.2, p.2.1)))
      (encProd (encProd encFloor encPoint) (encProd encBorder encPoint)) encBool :=
    computable_arcT.comp (((ComputableInPolyTime.fst _ _).comp x).prod
      (((ComputableInPolyTime.snd _ _).comp x).prod ((ComputableInPolyTime.fst _ _).comp y)))
  have f : ComputableInPolyTime (fun x : Floor × Cell => (nbrs x.2).filter fun n => arcT (x.1, (x.2, n.1)))
      (encProd encFloor encPoint) (encList (encProd encBorder encPoint)) := ComputableInPolyTime.filterWithInput n t
  exact ComputableInPolyTime.mapWithInput f (((ComputableInPolyTime.snd _ _).comp x).prod ((ComputableInPolyTime.snd _ _).comp y))

theorem computable_arcs : ComputableInPolyTime arcs encFloor (encList encArc) :=
  ComputableInPolyTime.flatMapWithInput (computable_cells.comp computable_walls) computable_arcsOf

theorem computable_code : ComputableInPolyTime code encPoint encNat := by
  unfold code; exact .binary_pair

theorem computable_reachCNF : ComputableInPolyTime (fun F : Floor => reachCNF (arcs F) F.start F.target) encFloor encCNF := by
  have u : ∀ b : Bool, ComputableInPolyTime (fun v : ℕ => [(v, b)]) encNat (encList (encProd encNat encBool)) := by
    intro b; polytime
  have c : ComputableInPolyTime (fun p : ℕ × ℕ => [(p.1, false), (p.2, true)]) (encProd encNat encNat)
      (encList (encProd encNat encBool)) := by polytime
  have cl : ComputableInPolyTime (fun p : Cell × Cell => [(code p.1, false), (code p.2, true)]) encArc
      (encList (encProd encNat encBool)) := c.comp ((computable_code.comp (.fst _ _)).prod (computable_code.comp (.snd _ _)))
  have m : ComputableInPolyTime (fun F : Floor => (arcs F).map fun p => [(code p.1, false), (code p.2, true)]) encFloor
      (encList (encList (encProd encNat encBool))) := (ComputableInPolyTime.map cl).comp computable_arcs
  have cons : ComputableInPolyTime (fun x : List (ℕ × Bool) × List (List (ℕ × Bool)) => x.1 :: x.2)
      (encProd (encList (encProd encNat encBool)) (encList (encList (encProd encNat encBool))))
      (encList (encList (encProd encNat encBool))) := by polytime
  exact cons.comp (((u true).comp (computable_code.comp computable_start)).prod
    (cons.comp (((u false).comp (computable_code.comp computable_target)).prod m)))

theorem computable_enclosedT : ComputableInPolyTime enclosedT encFloor encBool := by
  have t : ComputableInPolyTime (fun x : ((Floor × Border) × Border) × Border =>
      boxT (x.1.1.1, ((x.1.1.2.x, x.1.1.2.y), (x.1.2.x, x.2.y)))) (encProd (encProd (encProd encFloor encBorder) encBorder) encBorder)
      encBool := by
    have p : ComputableInPolyTime (fun x : ((Floor × Border) × Border) × Border =>
        (((x.1.1.2.x, x.1.1.2.y), (x.1.2.x, x.2.y)) : Box)) (encProd (encProd (encProd encFloor encBorder) encBorder) encBorder)
        encBox := by polytime
    exact computable_boxT.comp (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))).prod p)
  have t2 : ComputableInPolyTime (fun x : (Floor × Border) × Border => x.1.1.walls.any fun c =>
      boxT (x.1.1, ((x.1.2.x, x.1.2.y), (x.2.x, c.y)))) (encProd (encProd encFloor encBorder) encBorder) encBool :=
    ComputableInPolyTime.anyWith t .id' (computable_walls.comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have t1 : ComputableInPolyTime (fun x : Floor × Border => x.1.walls.any fun b => x.1.walls.any fun c =>
      boxT (x.1, ((x.2.x, x.2.y), (b.x, c.y)))) (encProd encFloor encBorder) encBool :=
    ComputableInPolyTime.anyWith t2 .id' (computable_walls.comp (.fst _ _))
  exact ComputableInPolyTime.anyWith t1 .id' computable_walls

theorem computable_clashT : ComputableInPolyTime clashT (encProd encDoor encDoor) encBool := by
  have t : ComputableInPolyTime (fun x : (Cell × Border) × (Cell × Border) => decide (x.2.2 = x.1.2))
      (encProd (encProd encPoint encBorder) (encProd encPoint encBorder)) encBool :=
    computable_eqBorder.comp (((ComputableInPolyTime.snd _ _).comp (.snd _ _)).prod ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
  have a : ComputableInPolyTime (fun x : Door × (Cell × Border) => (openings x.1).any fun o' => decide (o'.2 = x.2.2))
      (encProd encDoor (encProd encPoint encBorder)) encBool :=
    ComputableInPolyTime.anyWith t (.snd _ _) (computable_openings.comp (.fst _ _))
  have b : ComputableInPolyTime (fun x : Door × (Cell × Border) => decide (x.1.border = x.2.2))
      (encProd encDoor (encProd encPoint encBorder)) encBool :=
    computable_eqBorder.comp ((computable_border.comp (.fst _ _)).prod ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
  have c : ComputableInPolyTime (fun x : Door × (Cell × Border) => decide (x.1.border = x.2.2) ||
      (openings x.1).any fun o' => decide (o'.2 = x.2.2)) (encProd encDoor (encProd encPoint encBorder)) encBool :=
    computable_or.comp (b.prod a)
  exact ComputableInPolyTime.anyWith c (.snd _ _) (computable_openings.comp (.fst _ _))

theorem computable_apartT : ComputableInPolyTime apartT (encList encDoor) encBool := by
  have e : ComputableInPolyTime (fun x : Door × Door => decide (x.1 = x.2)) (encProd encDoor encDoor) encBool :=
    .decide_eq' (.fst _ _) (.snd _ _)
  have t : ComputableInPolyTime (fun x : Door × Door => decide (x.1 = x.2) || !clashT (x.1, x.2)) (encProd encDoor encDoor)
      encBool := computable_or.comp (e.prod (computable_not.comp computable_clashT))
  have u : ComputableInPolyTime (fun x : List Door × Door => x.1.all fun d' => decide (x.2 = d') || !clashT (x.2, d'))
      (encProd (encList encDoor) encDoor) encBool := ComputableInPolyTime.allWith t (.snd _ _) (.fst _ _)
  exact ComputableInPolyTime.allWith u .id' .id'

/-- **Pull-Open-Doors is in P** if no two doors ever need the same border. -/
theorem pull_apart_mem_P : {F : Floor | F ∈ PullOpenDoors ∧ F.Apart} ∈ P encFloor := by
  obtain ⟨sat, hs, hsat⟩ := exists_twoSat_decider
  have m : ComputableInPolyTime (fun F : Floor => F.doors.map Door.border) encFloor (encList encBorder) :=
    (ComputableInPolyTime.map computable_border).comp computable_doors
  have nd : ComputableInPolyTime (fun F : Floor => decide (F.doors.map Door.border).Nodup) encFloor encBool := .decide_nodup m
  refine mem_P.2 ⟨fun F => (enclosedT F && decide (F.doors.map Door.border).Nodup) &&
    (apartT F.doors && !sat (reachCNF (arcs F) F.start F.target)),
    computable_and.comp ((computable_and.comp (computable_enclosedT.prod nd)).prod
      (computable_and.comp ((computable_apartT.comp computable_doors).prod
        (computable_not.comp (hs.comp computable_reachCNF))))), fun F => ?_⟩
  simp only [Bool.and_eq_true, enclosedT_iff, decide_eq_true_eq, apartT_iff, Bool.not_eq_true']
  rw [← Bool.not_eq_true, ← hsat, reachCNF_iff, not_not]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2⟩, h4, (reach_arcs h1 _).2 ((solvable_pull_iff h2 h4).1 h3)⟩
  · rintro ⟨⟨h1, h2⟩, h4, h3⟩
    exact ⟨⟨⟨h1, h2⟩, (solvable_pull_iff h2 h4).2 ((reach_arcs h1 _).1 h3)⟩, h4⟩

/-- Test for legal placements of circular doors. -/
def circularT (D : List Door) : Bool :=
  D.zipIdx.all fun a => D.zipIdx.all fun b => decide (a.2 = b.2) ||
    !circleConflict ((a.1.toThreshold, a.1.toOrientation), (b.1.toThreshold, b.1.toOrientation))

theorem circularT_iff {F : Floor} : circularT F.doors = true ↔ F.Legal .circular := by
  have hne : ∀ d : Door, d.toThreshold.a ≠ d.toThreshold.b := by
    intro d; unfold Door.toThreshold; split <;> simp
  simp only [circularT, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Prod.forall,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  constructor
  · intro h i j hij hI
    rcases h (F.doors.get i) i ⟨i.2, rfl⟩ (F.doors.get j) j ⟨j.2, rfl⟩ with e | e
    · exact hij (Fin.ext e)
    · rw [(circleConflict_iff (hne _) (hne _) _ _).2 hI] at e; exact absurd e (by simp)
  · intro h a i hi b j hj
    obtain ⟨hi, h1⟩ := hi
    obtain ⟨hj, h2⟩ := hj
    by_cases e : i = j
    · exact .inl e
    · refine .inr (Bool.eq_false_iff.2 fun hC => ?_)
      rw [← h1, ← h2] at hC
      exact h (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun e' => e (congrArg Fin.val e')) ((circleConflict_iff (hne _) (hne _) _ _).1 hC)

theorem computable_circularT : ComputableInPolyTime circularT (encList encDoor) encBool := by
  have T : ComputableInPolyTime Door.toThreshold encDoor encThreshold := by
    have v : ComputableInPolyTime (fun d : Door => d.border.vertical) encDoor encBool := by polytime
    have a : ComputableInPolyTime (fun d : Door => (⟨(d.border.x, d.border.y), (d.border.x, d.border.y + 1)⟩ : Threshold))
        encDoor encThreshold := by polytime
    have b : ComputableInPolyTime (fun d : Door => (⟨(d.border.x, d.border.y), (d.border.x + 1, d.border.y)⟩ : Threshold))
        encDoor encThreshold := by polytime
    exact v.ite a b
  have S : ComputableInPolyTime (fun d : Door => d.toOrientation.side) encDoor encBool := by
    have v : ComputableInPolyTime (fun d : Door => d.border.vertical) encDoor encBool := by polytime
    have s : ComputableInPolyTime (fun d : Door => d.side) encDoor encBool := by polytime
    exact v.ite (computable_not.comp s) s
  have H : ComputableInPolyTime (fun d : Door => d.hinge) encDoor encBool := by polytime
  have O : ComputableInPolyTime Door.toOrientation encDoor encOrientation := encOrientation_mk_polyTime S H
  have eq : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 = x.2)) (encProd encUnary encUnary) encBool := by polytime
  have t : ComputableInPolyTime (fun x : (Door × ℕ) × (Door × ℕ) => decide (x.1.2 = x.2.2) ||
      !circleConflict ((x.1.1.toThreshold, x.1.1.toOrientation), (x.2.1.toThreshold, x.2.1.toOrientation)))
      (encProd (encProd encDoor encUnary) (encProd encDoor encUnary)) encBool := by
    have a := (ComputableInPolyTime.fst encDoor encUnary).comp (.fst _ (encProd encDoor encUnary))
    have i := (ComputableInPolyTime.snd encDoor encUnary).comp (.fst _ (encProd encDoor encUnary))
    have b := (ComputableInPolyTime.fst encDoor encUnary).comp (.snd (encProd encDoor encUnary) _)
    have j := (ComputableInPolyTime.snd encDoor encUnary).comp (.snd (encProd encDoor encUnary) _)
    exact computable_or.comp ((eq.comp (i.prod j)).prod (computable_not.comp (computable_circleConflict.comp
      (((T.comp a).prod (O.comp a)).prod ((T.comp b).prod (O.comp b))))))
  have z := ComputableInPolyTime.zipIdx encDoor
  have u : ComputableInPolyTime (fun x : List Door × (Door × ℕ) => x.1.zipIdx.all fun b => decide (x.2.2 = b.2) ||
      !circleConflict ((x.2.1.toThreshold, x.2.1.toOrientation), (b.1.toThreshold, b.1.toOrientation)))
      (encProd (encList encDoor) (encProd encDoor encUnary)) encBool :=
    ComputableInPolyTime.allWith t (.snd _ _) (z.comp (.fst _ _))
  exact ComputableInPolyTime.allWith u .id' z

theorem pull_legal_mem_P {S : Shape} {test : List Door → Bool} (ht : ComputableInPolyTime test (encList encDoor) encBool)
    (h : ∀ F : Floor, test F.doors = true ↔ F.Legal S) : {F : Floor | F ∈ PullOpenDoors ∧ F.Legal S} ∈ P encFloor := by
  have hL : {F : Floor | F.Legal S} ∈ P encFloor := mem_P.2 ⟨_, ht.comp computable_doors, fun F => (h F).symm⟩
  have e : {F : Floor | F ∈ PullOpenDoors ∧ F.Legal S} = {F : Floor | F ∈ PullOpenDoors ∧ F.Apart} ∩ {F : Floor | F.Legal S} := by
    ext F
    exact ⟨fun h => ⟨⟨h.1, h.2.apart⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e]
  exact inter_mem_P pull_apart_mem_P hL

/-- **Pull-Open-Doors with a legal placement of circular doors is in P.** -/
theorem pull_circular_mem_P : {F : Floor | F ∈ PullOpenDoors ∧ F.Legal .circular} ∈ P encFloor :=
  pull_legal_mem_P computable_circularT fun _ => circularT_iff

/-- **Pull-Open-Doors with a legal placement of squared doors is in P.** -/
theorem pull_squared_mem_P : {F : Floor | F ∈ PullOpenDoors ∧ F.Legal .squared} ∈ P encFloor :=
  pull_legal_mem_P computable_legalT fun _ => legalT_iff

end Doors.Motion
