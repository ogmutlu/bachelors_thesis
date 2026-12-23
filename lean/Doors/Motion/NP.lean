import Doors.Motion.Witness
import Doors.Motion.TileTable
import Doors.Squared.Theorems
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-!
# Motion planning with doors is in NP

A certificate consists of the box that encloses the floor and of a short run.
-/

namespace Doors

open Cslib.Complexity Turing.MultiTapeTM

/-- Membership in NP by certificates of any type with a decoder. -/
theorem mem_NP_of_check {α C : Type} {enc : α ↪ List Bool} {encC : C ↪ List Bool} {A : Set α} (D : Decoder encC)
    (check : α × C → Bool) (hc : ComputableInPolyTime check (encProd enc encC) encBool) (p : Polynomial ℕ)
    (sound : ∀ a c, check (a, c) = true → a ∈ A)
    (complete : ∀ a ∈ A, ∃ c, check (a, c) = true ∧ (encC c).length ≤ p.eval (enc a).length) : A ∈ NP enc := by
  refine mem_NP_iff_polyBalanced.2 ⟨{x | x.2.length ≤ p.eval (enc x.1).length ∧ check (x.1, D.decode x.2) = true},
    ⟨_, .polynomial_eval p, fun x hx => hx.1⟩, ?_, ?_⟩
  · have e : ComputableInPolyTime (fun x : α × List Bool => p.eval (enc x.1).length) (encProd enc encBits) encUnary := by
      polytime
    have l : ComputableInPolyTime (fun x : α × List Bool => x.2.length) (encProd enc encBits) encUnary := by polytime
    have t : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 ≤ x.2)) (encProd encUnary encUnary) encBool := by polytime
    have a : ComputableInPolyTime (fun x : Bool × Bool => x.1 && x.2) (encProd encBool encBool) encBool := .of_finite _
    refine ⟨_, a.comp ((t.comp (l.prod e)).prod (hc.comp ((ComputableInPolyTime.fst _ _).prod
      (D.computableInPolyTime.comp (.snd _ _))))), fun x => ?_⟩
    simp
  · ext a
    constructor
    · rintro ⟨⟨a, w⟩, ⟨-, h⟩, rfl⟩
      exact sound _ _ h
    · intro ha
      obtain ⟨c, h1, h2⟩ := complete a ha
      exact ⟨(a, encC c), ⟨h2, by simpa only [D.decode_enc] using h1⟩, rfl⟩

namespace Motion

/-! ### The tests -/

/-- `opening` as a list. -/
def openings (d : Door) : List (Cell × Border) :=
  if d.border.vertical then
    if d.side then [((d.border.x, d.border.y), ⟨false, d.border.x, d.border.y + d.hinge.toNat⟩)]
    else if d.border.x = 0 then [] else [((d.border.x - 1, d.border.y), ⟨false, d.border.x - 1, d.border.y + d.hinge.toNat⟩)]
  else
    if d.side then [((d.border.x, d.border.y), ⟨true, d.border.x + d.hinge.toNat, d.border.y⟩)]
    else if d.border.y = 0 then [] else [((d.border.x, d.border.y - 1), ⟨true, d.border.x + d.hinge.toNat, d.border.y - 1⟩)]

theorem mem_openings {d : Door} {o : Cell × Border} : o ∈ openings d ↔ OpensInto d o.1 o.2 := by
  rw [← opening_iff]
  obtain ⟨⟨v, x, y⟩, s, i⟩ := d
  cases v <;> cases s <;> cases x <;> cases y <;> simp [openings, opening, eq_comm]

/-- Test for `Occ`. -/
def occT (x : (List Door × List Door) × Border) : Bool :=
  x.1.1.any fun d => if d ∈ x.1.2 then (openings d).any fun o => decide (o.2 = x.2) else decide (d.border = x.2)

theorem occT_iff {D O : List Door} {b : Border} : occT ((D, O), b) = true ↔ Occ D O b := by
  simp only [occT, List.any_eq_true, Occ]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  by_cases h : d ∈ O
  · simp only [h, ite_true, true_and, not_true_eq_false, false_and, or_false, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨o, h1, rfl⟩; exact ⟨_, mem_openings.1 h1⟩
    · rintro ⟨c, hc⟩; exact ⟨(c, b), mem_openings.2 hc, rfl⟩
  · simp [h]

/-- A state of a run. -/
abbrev RState := Cell × List Door

/-- The allowed actions. -/
def actSet (p : Bool × Bool) : Set Action := {a | (a = .push ∧ p.1 = true) ∨ (a = .pull ∧ p.2 = true)}

/-- The agent walks. -/
def walkT (x : Floor × (RState × RState)) : Bool :=
  decide (x.2.2.2 = x.2.1.2) && (nbrs x.2.1.1).any fun y =>
    decide (y.2 = x.2.2.1) && (!decide (y.1 ∈ x.1.walls) && !occT ((x.1.doors, x.2.1.2), y.1))

/-- The agent can open the door `d`. -/
def openT (p : Bool × Bool) (x : (List Door × RState) × Door) : Bool :=
  !decide (x.2 ∈ x.1.2.2) && (nbrs x.1.2.1).any fun y => decide (y.1 = x.2.border) && (openings x.2).any fun o =>
    !occT ((x.1.1, x.1.2.2), o.2) && ((decide (o.1 = y.2) && p.1) || (decide (o.1 = x.1.2.1) && p.2))

/-- One action of the agent. -/
def stepT (p : Bool × Bool) (x : Floor × (RState × RState)) : Bool :=
  walkT x || (decide (x.2.2.1 = x.2.1.1) && x.1.doors.any fun d =>
    decide (x.2.2.2 = d :: x.2.1.2) && openT p ((x.1.doors, x.2.1), d))

theorem stepT_iff {p : Bool × Bool} {F : Floor} {s s' : RState} : stepT p (F, (s, s')) = true ↔
    LStep (· ∈ F.walls) F.doors (actSet p) s s' := by
  obtain ⟨c, O⟩ := s
  obtain ⟨c', O'⟩ := s'
  have occ : ∀ O b, occT ((F.doors, O), b) = false ↔ ¬ Occ F.doors O b := by
    intro O b; rw [← occT_iff]; simp
  simp only [stepT, walkT, openT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, occ]
  constructor
  · rintro (⟨rfl, ⟨b, a⟩, h1, rfl, h2, h3⟩ | ⟨rfl, d, h1, rfl, h2, ⟨b, a⟩, h3, rfl, ⟨e, t⟩, h4, h5, h6⟩)
    · exact .walk (mem_nbrs.1 h1) h2 h3
    · refine .open_ h1 h2 (mem_nbrs.1 h3) (mem_openings.1 h4) h5 ?_
      rcases h6 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact .inl ⟨rfl, .inl ⟨rfl, h⟩⟩
      · exact .inr ⟨rfl, .inr ⟨rfl, h⟩⟩
  · intro h
    cases h with
    | @walk _ _ _ b h1 h2 h3 => exact .inl ⟨rfl, (b, c'), mem_nbrs.2 h1, rfl, h2, h3⟩
    | @open_ _ a e _ d b h1 h2 h3 h4 h5 h6 =>
      refine .inr ⟨rfl, d, h1, rfl, h2, (d.border, a), mem_nbrs.2 h3, rfl, (e, b), mem_openings.2 h4, h5, ?_⟩
      rcases h6 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rcases h with ⟨-, h⟩ | ⟨h, -⟩
        exacts [.inl ⟨rfl, h⟩, absurd h (by simp)]
      · rcases h with ⟨h, -⟩ | ⟨-, h⟩
        exacts [absurd h (by simp), .inr ⟨rfl, h⟩]

/-- A box, given by two corners. -/
abbrev Box := (ℕ × ℕ) × (ℕ × ℕ)

/-- Test for `Border.InBox`. -/
def inBoxT (x : Box × Border) : Bool :=
  decide (x.1.1.1 ≤ x.2.x ∧ x.1.1.2 ≤ x.2.y) && if x.2.vertical then decide (x.2.x ≤ x.1.2.1 ∧ x.2.y < x.1.2.2)
    else decide (x.2.x < x.1.2.1 ∧ x.2.y ≤ x.1.2.2)

theorem inBoxT_iff {B : Box} {b : Border} : inBoxT (B, b) = true ↔ b.InBox B.1.1 B.1.2 B.2.1 B.2.2 := by
  simp only [inBoxT, Border.InBox, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  cases b.vertical <;> simp

/-- Test for the cells. -/
def cellT (x : Box × Cell) : Bool :=
  decide ((x.1.1.1 ≤ x.2.1 ∧ x.2.1 < x.1.2.1) ∧ (x.1.1.2 ≤ x.2.2 ∧ x.2.2 < x.1.2.2))

/-- The walls at distance `k` from the corner. -/
def sideT (x : (List Border × Box) × ℕ) : Bool :=
  (decide (x.1.2.2.1 ≤ x.1.2.1.1 + x.2) || (decide ((⟨false, x.1.2.1.1 + x.2, x.1.2.1.2⟩ : Border) ∈ x.1.1) &&
      decide ((⟨false, x.1.2.1.1 + x.2, x.1.2.2.2⟩ : Border) ∈ x.1.1))) &&
    (decide (x.1.2.2.2 ≤ x.1.2.1.2 + x.2) || (decide ((⟨true, x.1.2.1.1, x.1.2.1.2 + x.2⟩ : Border) ∈ x.1.1) &&
      decide ((⟨true, x.1.2.2.1, x.1.2.1.2 + x.2⟩ : Border) ∈ x.1.1)))

/-- The size of the box. -/
def sizeT (x : ℕ × Box) : Bool :=
  decide ((x.2.1.1 < x.2.2.1 ∧ x.2.1.2 < x.2.2.2) ∧ (x.2.2.1 ≤ x.2.1.1 + x.1 ∧ x.2.2.2 ≤ x.2.1.2 + x.1))

/-- Test for the box. -/
def boxT (x : Floor × Box) : Bool :=
  (sizeT (x.1.walls.length, x.2) && (List.range x.1.walls.length).all fun k => sideT ((x.1.walls, x.2), k)) &&
    ((x.1.walls.all fun b => inBoxT (x.2, b)) && ((x.1.doors.all fun d => inBoxT (x.2, d.border)) &&
      (cellT (x.2, x.1.start) && cellT (x.2, x.1.target))))

theorem boxT_iff {F : Floor} {B : Box} : boxT (F, B) = true ↔ BoxOk F B := by
  simp only [boxT, sizeT, sideT, cellT, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, inBoxT_iff, BoxOk]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6, h7, ⟨⟨h8, h9⟩, h10, h11⟩, ⟨h12, h13⟩, h14, h15⟩
    refine ⟨h1, h2, fun x hx hx' => ?_, fun y hy hy' => ?_, h6, h7, ?_⟩
    · have := (h5 (x - B.1.1) (by omega)).1.resolve_left (by omega)
      rwa [show B.1.1 + (x - B.1.1) = x by omega] at this
    · have := (h5 (y - B.1.2) (by omega)).2.resolve_left (by omega)
      rwa [show B.1.2 + (y - B.1.2) = y by omega] at this
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      exacts [⟨h8, h9, h10, h11⟩, ⟨h12, h13, h14, h15⟩]
  · intro h
    obtain ⟨w1, w2⟩ := BoxOk.width h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨a1, a2, a3, a4⟩ := h7 F.start (by simp)
    obtain ⟨b1, b2, b3, b4⟩ := h7 F.target (by simp)
    refine ⟨⟨⟨⟨h1, h2⟩, by omega, by omega⟩, fun k _ => ⟨?_, ?_⟩⟩, h5, h6, ⟨⟨a1, a2⟩, a3, a4⟩, ⟨b1, b2⟩, b3, b4⟩
    · by_cases hk : B.2.1 ≤ B.1.1 + k
      · exact .inl hk
      · exact .inr (h3 _ (by omega) (by omega))
    · by_cases hk : B.2.2 ≤ B.1.2 + k
      · exact .inl hk
      · exact .inr (h4 _ (by omega) (by omega))

/-- The type of the certificates. -/
abbrev Cert := Box × List RState

/-- **The verifier.** -/
def verify (p : Bool × Bool) (x : Floor × Cert) : Bool :=
  (boxT (x.1, x.2.1) && decide (x.1.doors.map Door.border).Nodup) &&
    ((((x.1.start, []) :: x.2.2).zip x.2.2).all (fun q => stepT p (x.1, q)) &&
      ((x.1.start, ([] : List Door)) :: x.2.2).any fun s => decide (s.1 = x.1.target))

theorem verify_iff {p : Bool × Bool} {F : Floor} {B : Box} {l : List RState} : verify p (F, (B, l)) = true ↔
    BoxOk F B ∧ (F.doors.map Door.border).Nodup ∧
      List.IsChain (LStep (· ∈ F.walls) F.doors (actSet p)) ((F.start, []) :: l) ∧
        ∃ s ∈ (F.start, ([] : List Door)) :: l, s.1 = F.target := by
  simp only [verify, Bool.and_eq_true, boxT_iff, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, chain_iff_zip,
    and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun q _ => ?_
  exact stepT_iff (s := q.1) (s' := q.2)

/-- Test for legal placements. -/
def legalT (D : List Door) : Bool :=
  D.zipIdx.all fun a => D.zipIdx.all fun b => decide (a.2 = b.2) ||
    !squareConflict ((a.1.toThreshold, a.1.toOrientation.side), (b.1.toThreshold, b.1.toOrientation.side))

theorem legalT_iff {F : Floor} : legalT F.doors = true ↔ F.LegalSquared := by
  have hne : ∀ d : Door, d.toThreshold.a ≠ d.toThreshold.b := by
    intro d; unfold Door.toThreshold; split <;> simp
  have hc : ∀ d d' : Door, squareConflict ((d.toThreshold, d.toOrientation.side), (d'.toThreshold, d'.toOrientation.side)) =
      true ↔ Interferes .squared d.toThreshold d.toOrientation d'.toThreshold d'.toOrientation := by
    intro d d'
    rw [squareConflict_iff (hne d'), Interferes, Interferes, doorRegion_squared_hinge _ _ false d.toOrientation.hinge,
      doorRegion_squared_hinge _ _ false d'.toOrientation.hinge]
  simp only [legalT, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Prod.forall,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  constructor
  · intro h i j hij hI
    rcases h (F.doors.get i) i ⟨i.2, rfl⟩ (F.doors.get j) j ⟨j.2, rfl⟩ with e | e
    · exact hij (Fin.ext e)
    · rw [(hc _ _).2 hI] at e; exact absurd e (by simp)
  · intro h a i hi b j hj
    obtain ⟨hi, h1⟩ := hi
    obtain ⟨hj, h2⟩ := hj
    by_cases e : i = j
    · exact .inl e
    · refine .inr (Bool.eq_false_iff.2 fun hC => ?_)
      rw [← h1, ← h2] at hC
      exact h (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun e' => e (congrArg Fin.val e')) ((hc _ _).1 hC)

/-! ### Polynomial time -/

/-- Encoding of the states. -/
abbrev encState : RState ↪ List Bool := encProd encPoint (encList encDoor)

/-- Encoding of the boxes. -/
abbrev encBox : Box ↪ List Bool := encProd (encProd encNat encNat) (encProd encNat encNat)

/-- Encoding of the certificates. -/
abbrev encCert : Cert ↪ List Bool := encProd encBox (encList encState)

/-- Decoder of the doors. -/
def doorDecoder : Decoder encDoor :=
  (Decoder.pair (Decoder.pair .bool (Decoder.pair .nat .nat)) (Decoder.pair .bool .bool)).map
    (fun x => ⟨⟨x.1.1, x.1.2.1, x.1.2.2⟩, x.2.1, x.2.2⟩)
    (fun d => ((d.border.vertical, (d.border.x, d.border.y)), (d.side, d.hinge))) (fun _ => rfl) fun _ => rfl

/-- Decoder of the certificates. -/
def certDecoder : Decoder encCert :=
  .pair (.pair (.pair .nat .nat) (.pair .nat .nat)) (.list (.pair (.pair .nat .nat) (.list doorDecoder)))

theorem computable_and : ComputableInPolyTime (fun x : Bool × Bool => x.1 && x.2) (encProd encBool encBool) encBool :=
  .of_finite _

theorem computable_or : ComputableInPolyTime (fun x : Bool × Bool => x.1 || x.2) (encProd encBool encBool) encBool :=
  .of_finite _

theorem computable_not : ComputableInPolyTime (fun x : Bool => !x) encBool encBool := .of_finite _

theorem computable_border : ComputableInPolyTime Door.border encDoor encBorder := by polytime

theorem computable_openings : ComputableInPolyTime openings encDoor (encList (encProd encPoint encBorder)) := by
  have v : ComputableInPolyTime (fun d : Door => d.border.vertical) encDoor encBool := by polytime
  have s : ComputableInPolyTime (fun d : Door => d.side) encDoor encBool := by polytime
  have x : ComputableInPolyTime (fun d : Door => d.border.x) encDoor encNat := by polytime
  have y : ComputableInPolyTime (fun d : Door => d.border.y) encDoor encNat := by polytime
  have h : ComputableInPolyTime (fun d : Door => d.hinge.toNat) encDoor encNat := by
    have a : ComputableInPolyTime Bool.toNat encBool encNat := .of_finite _
    have b : ComputableInPolyTime (fun d : Door => d.hinge) encDoor encBool := by polytime
    exact a.comp b
  have add : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + x.2) (encProd encNat encNat) encNat := by polytime
  have sub : ComputableInPolyTime (fun x : ℕ => x - 1) encNat encNat := by polytime
  have zero : ComputableInPolyTime (fun x : ℕ => decide (x = 0)) encNat encBool := by polytime
  have one : ComputableInPolyTime (fun x : Cell × Border => [x]) (encProd encPoint encBorder)
      (encList (encProd encPoint encBorder)) := by polytime
  have r := v.ite
    (s.ite (one.comp ((x.prod y).prod (encBorder_mk_polyTime (.const false) x (add.comp (y.prod h)))))
      ((zero.comp x).ite (.const []) (one.comp (((sub.comp x).prod y).prod
        (encBorder_mk_polyTime (.const false) (sub.comp x) (add.comp (y.prod h)))))))
    (s.ite (one.comp ((x.prod y).prod (encBorder_mk_polyTime (.const true) (add.comp (x.prod h)) y)))
      ((zero.comp y).ite (.const []) (one.comp ((x.prod (sub.comp y)).prod
        (encBorder_mk_polyTime (.const true) (add.comp (x.prod h)) (sub.comp y))))))
  refine (congrArg (fun f => ComputableInPolyTime f encDoor (encList (encProd encPoint encBorder)))
    (funext fun d => ?_)).mpr r
  simp only [openings, Function.comp_apply, decide_eq_true_eq]

theorem computable_nbrs : ComputableInPolyTime nbrs encPoint (encList (encProd encBorder encPoint)) := by
  have x : ComputableInPolyTime (fun c : Cell => c.1) encPoint encNat := by polytime
  have y : ComputableInPolyTime (fun c : Cell => c.2) encPoint encNat := by polytime
  have sub : ComputableInPolyTime (fun x : ℕ => x - 1) encNat encNat := by polytime
  have suc : ComputableInPolyTime (fun x : ℕ => x + 1) encNat encNat := by polytime
  have zero : ComputableInPolyTime (fun x : ℕ => decide (x = 0)) encNat encBool := by polytime
  have one : ComputableInPolyTime (fun x : Border × Cell => [x]) (encProd encBorder encPoint)
      (encList (encProd encBorder encPoint)) := by polytime
  have app := ComputableInPolyTime.listAppend (encProd encBorder encPoint)
  have a := one.comp ((encBorder_mk_polyTime (.const true) (suc.comp x) y).prod ((suc.comp x).prod y))
  have b := one.comp ((encBorder_mk_polyTime (.const false) x (suc.comp y)).prod (x.prod (suc.comp y)))
  have c := (zero.comp x).ite (.const []) (one.comp ((encBorder_mk_polyTime (.const true) x y).prod ((sub.comp x).prod y)))
  have d := (zero.comp y).ite (.const []) (one.comp ((encBorder_mk_polyTime (.const false) x y).prod (x.prod (sub.comp y))))
  refine (congrArg (fun f => ComputableInPolyTime f encPoint (encList (encProd encBorder encPoint)))
    (funext fun c => ?_)).mpr (app.comp ((app.comp ((app.comp (a.prod b)).prod c)).prod d))
  simp [nbrs, Function.comp_apply]

theorem computable_occT : ComputableInPolyTime occT (encProd (encProd (encList encDoor) (encList encDoor)) encBorder)
    encBool := by
  have eb : ComputableInPolyTime (fun x : Border × Border => decide (x.1 = x.2)) (encProd encBorder encBorder) encBool :=
    .decide_eq' (.fst _ _) (.snd _ _)
  have mem : ComputableInPolyTime (fun x : Door × List Door => decide (x.1 ∈ x.2)) (encProd encDoor (encList encDoor))
      encBool := .decide_mem (.snd _ _) (.fst _ _)
  have i1 : ComputableInPolyTime (fun x : (Border × Door) × (Cell × Border) => decide (x.2.2 = x.1.1))
      (encProd (encProd encBorder encDoor) (encProd encPoint encBorder)) encBool :=
    eb.comp (((ComputableInPolyTime.snd _ _).comp (.snd _ _)).prod ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
  have i2 : ComputableInPolyTime (fun x : Border × Door => (openings x.2).any fun o => decide (o.2 = x.1))
      (encProd encBorder encDoor) encBool :=
    ComputableInPolyTime.anyWith i1 .id' (computable_openings.comp (.snd _ _))
  have t : ComputableInPolyTime (fun x : ((List Door × List Door) × Border) × Door =>
      if decide (x.2 ∈ x.1.1.2) then (openings x.2).any fun o => decide (o.2 = x.1.2) else decide (x.2.border = x.1.2))
      (encProd (encProd (encProd (encList encDoor) (encList encDoor)) encBorder) encDoor) encBool := by
    have b := (ComputableInPolyTime.snd (encProd (encList encDoor) (encList encDoor)) encBorder).comp (.fst _ encDoor)
    have O := (ComputableInPolyTime.snd (encList encDoor) (encList encDoor)).comp
      ((ComputableInPolyTime.fst _ encBorder).comp (.fst _ encDoor))
    have d := ComputableInPolyTime.snd (encProd (encProd (encList encDoor) (encList encDoor)) encBorder) encDoor
    exact (mem.comp (d.prod O)).ite (i2.comp (b.prod d)) (eb.comp ((computable_border.comp d).prod b))
  refine (congrArg (fun f => ComputableInPolyTime f (encProd (encProd (encList encDoor) (encList encDoor)) encBorder)
    encBool) (funext fun x => ?_)).mpr (ComputableInPolyTime.anyWith t .id'
      ((ComputableInPolyTime.fst (encList encDoor) (encList encDoor)).comp (.fst _ _)))
  simp only [occT, decide_eq_true_eq, Function.comp_apply]

/-- Encoding of the input of `stepT`. -/
abbrev encStep : Floor × (RState × RState) ↪ List Bool := encProd encFloor (encProd encState encState)

theorem computable_eqCell : ComputableInPolyTime (fun x : Cell × Cell => decide (x.1 = x.2)) (encProd encPoint encPoint)
    encBool := .decide_eq' (.fst _ _) (.snd _ _)

theorem computable_eqBorder : ComputableInPolyTime (fun x : Border × Border => decide (x.1 = x.2))
    (encProd encBorder encBorder) encBool := .decide_eq' (.fst _ _) (.snd _ _)

theorem computable_eqDoors : ComputableInPolyTime (fun x : List Door × List Door => decide (x.1 = x.2))
    (encProd (encList encDoor) (encList encDoor)) encBool := .decide_eq' (.fst _ _) (.snd _ _)

theorem computable_doors : ComputableInPolyTime Floor.doors encFloor (encList encDoor) := by polytime

theorem computable_walls : ComputableInPolyTime Floor.walls encFloor (encList encBorder) := by polytime

theorem computable_start : ComputableInPolyTime Floor.start encFloor encPoint := by polytime

theorem computable_target : ComputableInPolyTime Floor.target encFloor encPoint := by polytime

theorem computable_walkT : ComputableInPolyTime walkT encStep encBool := by
  have mem : ComputableInPolyTime (fun x : Border × List Border => decide (x.1 ∈ x.2)) (encProd encBorder (encList encBorder))
      encBool := .decide_mem (.snd _ _) (.fst _ _)
  have F := ComputableInPolyTime.fst encFloor (encProd encState encState)
  have s := (ComputableInPolyTime.fst encState encState).comp (.snd encFloor _)
  have s' := (ComputableInPolyTime.snd encState encState).comp (.snd encFloor _)
  have c := (ComputableInPolyTime.fst encPoint (encList encDoor)).comp s
  have c' := (ComputableInPolyTime.fst encPoint (encList encDoor)).comp s'
  have O := (ComputableInPolyTime.snd encPoint (encList encDoor)).comp s
  have O' := (ComputableInPolyTime.snd encPoint (encList encDoor)).comp s'
  have f {γ : Type} {e : γ ↪ List Bool} {g : Floor × (RState × RState) → γ} (h : ComputableInPolyTime g encStep e) :=
    h.comp (.fst encStep (encProd encBorder encPoint))
  have y := ComputableInPolyTime.snd encStep (encProd encBorder encPoint)
  have b := (ComputableInPolyTime.fst encBorder encPoint).comp y
  have a := (ComputableInPolyTime.snd encBorder encPoint).comp y
  have t : ComputableInPolyTime (fun x : (Floor × (RState × RState)) × (Border × Cell) =>
      decide (x.2.2 = x.1.2.2.1) && (!decide (x.2.1 ∈ x.1.1.walls) && !occT ((x.1.1.doors, x.1.2.1.2), x.2.1)))
      (encProd encStep (encProd encBorder encPoint)) encBool :=
    computable_and.comp ((computable_eqCell.comp (a.prod (f c'))).prod (computable_and.comp
      ((computable_not.comp (mem.comp (b.prod (f (computable_walls.comp F))))).prod
        (computable_not.comp (computable_occT.comp (((f (computable_doors.comp F)).prod (f O)).prod b))))))
  exact computable_and.comp ((computable_eqDoors.comp (O'.prod O)).prod
    (ComputableInPolyTime.anyWith t .id' (computable_nbrs.comp c)))

/-- Encoding of the input of `openT`. -/
abbrev encOpen : (List Door × RState) × Door ↪ List Bool := encProd (encProd (encList encDoor) encState) encDoor

theorem computable_openT (p : Bool × Bool) : ComputableInPolyTime (openT p) encOpen encBool := by
  have mem : ComputableInPolyTime (fun x : Door × List Door => decide (x.1 ∈ x.2)) (encProd encDoor (encList encDoor))
      encBool := .decide_mem (.snd _ _) (.fst _ _)
  have q : ComputableInPolyTime (fun x : Bool × Bool => (x.1 && p.1) || (x.2 && p.2)) (encProd encBool encBool) encBool :=
    .of_finite _
  have DS := ComputableInPolyTime.fst (encProd (encList encDoor) encState) encDoor
  have d := ComputableInPolyTime.snd (encProd (encList encDoor) encState) encDoor
  have D := (ComputableInPolyTime.fst (encList encDoor) encState).comp DS
  have s := (ComputableInPolyTime.snd (encList encDoor) encState).comp DS
  have c := (ComputableInPolyTime.fst encPoint (encList encDoor)).comp s
  have O := (ComputableInPolyTime.snd encPoint (encList encDoor)).comp s
  -- the innermost test
  have t2 : ComputableInPolyTime (fun x : (((List Door × RState) × Door) × (Border × Cell)) × (Cell × Border) =>
      !occT ((x.1.1.1.1, x.1.1.1.2.2), x.2.2) &&
        ((decide (x.2.1 = x.1.2.2) && p.1) || (decide (x.2.1 = x.1.1.1.2.1) && p.2)))
      (encProd (encProd encOpen (encProd encBorder encPoint)) (encProd encPoint encBorder)) encBool := by
    have o := ComputableInPolyTime.snd (encProd encOpen (encProd encBorder encPoint)) (encProd encPoint encBorder)
    have y := ComputableInPolyTime.fst (encProd encOpen (encProd encBorder encPoint)) (encProd encPoint encBorder)
    have z := (ComputableInPolyTime.fst encOpen (encProd encBorder encPoint)).comp y
    have a := (ComputableInPolyTime.snd encBorder encPoint).comp ((ComputableInPolyTime.snd encOpen _).comp y)
    exact computable_and.comp ((computable_not.comp (computable_occT.comp (((D.comp z).prod (O.comp z)).prod
      ((ComputableInPolyTime.snd encPoint encBorder).comp o)))).prod (q.comp
        ((computable_eqCell.comp (((ComputableInPolyTime.fst encPoint encBorder).comp o).prod a)).prod
          (computable_eqCell.comp (((ComputableInPolyTime.fst encPoint encBorder).comp o).prod (c.comp z))))))
  have t1 : ComputableInPolyTime (fun x : ((List Door × RState) × Door) × (Border × Cell) =>
      decide (x.2.1 = x.1.2.border) && (openings x.1.2).any fun o => !occT ((x.1.1.1, x.1.1.2.2), o.2) &&
        ((decide (o.1 = x.2.2) && p.1) || (decide (o.1 = x.1.1.2.1) && p.2)))
      (encProd encOpen (encProd encBorder encPoint)) encBool := by
    have z := ComputableInPolyTime.fst encOpen (encProd encBorder encPoint)
    have b := (ComputableInPolyTime.fst encBorder encPoint).comp (.snd encOpen _)
    exact computable_and.comp ((computable_eqBorder.comp (b.prod (computable_border.comp (d.comp z)))).prod
      (ComputableInPolyTime.anyWith t2 .id' (computable_openings.comp (d.comp z))))
  exact computable_and.comp ((computable_not.comp (mem.comp (d.prod O))).prod
    (ComputableInPolyTime.anyWith t1 .id' (computable_nbrs.comp c)))

theorem computable_stepT (p : Bool × Bool) : ComputableInPolyTime (stepT p) encStep encBool := by
  have F := ComputableInPolyTime.fst encFloor (encProd encState encState)
  have s := (ComputableInPolyTime.fst encState encState).comp (.snd encFloor _)
  have s' := (ComputableInPolyTime.snd encState encState).comp (.snd encFloor _)
  have c := (ComputableInPolyTime.fst encPoint (encList encDoor)).comp s
  have c' := (ComputableInPolyTime.fst encPoint (encList encDoor)).comp s'
  have O := (ComputableInPolyTime.snd encPoint (encList encDoor)).comp s
  have O' := (ComputableInPolyTime.snd encPoint (encList encDoor)).comp s'
  have cons : ComputableInPolyTime (fun x : Door × List Door => x.1 :: x.2) (encProd encDoor (encList encDoor))
      (encList encDoor) := by polytime
  have t : ComputableInPolyTime (fun x : (Floor × (RState × RState)) × Door =>
      decide (x.1.2.2.2 = x.2 :: x.1.2.1.2) && openT p ((x.1.1.doors, x.1.2.1), x.2)) (encProd encStep encDoor) encBool := by
    have z := ComputableInPolyTime.fst encStep encDoor
    have d := ComputableInPolyTime.snd encStep encDoor
    exact computable_and.comp ((computable_eqDoors.comp ((O'.comp z).prod (cons.comp (d.prod (O.comp z))))).prod
      ((computable_openT p).comp (((computable_doors.comp (F.comp z)).prod (s.comp z)).prod d)))
  exact computable_or.comp (computable_walkT.prod (computable_and.comp ((computable_eqCell.comp (c'.prod c)).prod
    (ComputableInPolyTime.anyWith t .id' (computable_doors.comp F)))))

theorem computable_inBoxT : ComputableInPolyTime inBoxT (encProd encBox encBorder) encBool := by
  have v : ComputableInPolyTime (fun x : Box × Border => x.2.vertical) (encProd encBox encBorder) encBool := by polytime
  have a : ComputableInPolyTime (fun x : Box × Border => decide (x.1.1.1 ≤ x.2.x ∧ x.1.1.2 ≤ x.2.y)) (encProd encBox encBorder)
      encBool := by polytime
  have b : ComputableInPolyTime (fun x : Box × Border => decide (x.2.x ≤ x.1.2.1 ∧ x.2.y < x.1.2.2))
      (encProd encBox encBorder) encBool := by polytime
  have c : ComputableInPolyTime (fun x : Box × Border => decide (x.2.x < x.1.2.1 ∧ x.2.y ≤ x.1.2.2))
      (encProd encBox encBorder) encBool := by polytime
  exact computable_and.comp (a.prod (v.ite b c))

theorem computable_cellT : ComputableInPolyTime cellT (encProd encBox encPoint) encBool := by
  unfold cellT; polytime

theorem computable_sizeT : ComputableInPolyTime sizeT (encProd encNat encBox) encBool := by
  unfold sizeT; polytime

theorem computable_sideT : ComputableInPolyTime sideT (encProd (encProd (encList encBorder) encBox) encNat) encBool := by
  have mem : ComputableInPolyTime (fun x : Border × List Border => decide (x.1 ∈ x.2)) (encProd encBorder (encList encBorder))
      encBool := .decide_mem (.snd _ _) (.fst _ _)
  have w := (ComputableInPolyTime.fst (encList encBorder) encBox).comp (.fst _ encNat)
  have B := (ComputableInPolyTime.snd (encList encBorder) encBox).comp (.fst _ encNat)
  have k := ComputableInPolyTime.snd (encProd (encList encBorder) encBox) encNat
  have x0 := (ComputableInPolyTime.fst encNat encNat).comp ((ComputableInPolyTime.fst _ (encProd encNat encNat)).comp B)
  have y0 := (ComputableInPolyTime.snd encNat encNat).comp ((ComputableInPolyTime.fst _ (encProd encNat encNat)).comp B)
  have x1 := (ComputableInPolyTime.fst encNat encNat).comp ((ComputableInPolyTime.snd (encProd encNat encNat) _).comp B)
  have y1 := (ComputableInPolyTime.snd encNat encNat).comp ((ComputableInPolyTime.snd (encProd encNat encNat) _).comp B)
  have add : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + x.2) (encProd encNat encNat) encNat := by polytime
  have le : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 ≤ x.2)) (encProd encNat encNat) encBool := by polytime
  have xk := add.comp (x0.prod k)
  have yk := add.comp (y0.prod k)
  exact computable_and.comp ((computable_or.comp ((le.comp (x1.prod xk)).prod (computable_and.comp
    ((mem.comp ((encBorder_mk_polyTime (.const false) xk y0).prod w)).prod
      (mem.comp ((encBorder_mk_polyTime (.const false) xk y1).prod w)))))).prod
    (computable_or.comp ((le.comp (y1.prod yk)).prod (computable_and.comp
      ((mem.comp ((encBorder_mk_polyTime (.const true) x0 yk).prod w)).prod
        (mem.comp ((encBorder_mk_polyTime (.const true) x1 yk).prod w)))))))

theorem computable_boxT : ComputableInPolyTime boxT (encProd encFloor encBox) encBool := by
  have F := ComputableInPolyTime.fst encFloor encBox
  have B := ComputableInPolyTime.snd encFloor encBox
  have w := computable_walls.comp F
  have n := (ComputableInPolyTime.length_list encBorder).comp w
  have a := computable_sizeT.comp ((ComputableInPolyTime.unary_to_binary.comp n).prod B)
  have b : ComputableInPolyTime (fun x : Floor × Box => (List.range x.1.walls.length).all fun k => sideT ((x.1.walls, x.2), k))
      (encProd encFloor encBox) encBool :=
    ComputableInPolyTime.allWith computable_sideT (w.prod B) (ComputableInPolyTime.range_binary.comp n)
  have c : ComputableInPolyTime (fun x : Floor × Box => x.1.walls.all fun b => inBoxT (x.2, b)) (encProd encFloor encBox)
      encBool := ComputableInPolyTime.allWith computable_inBoxT B w
  have t : ComputableInPolyTime (fun x : Box × Door => inBoxT (x.1, x.2.border)) (encProd encBox encDoor) encBool :=
    computable_inBoxT.comp ((ComputableInPolyTime.fst _ _).prod (computable_border.comp (.snd _ _)))
  have d : ComputableInPolyTime (fun x : Floor × Box => x.1.doors.all fun d => inBoxT (x.2, d.border)) (encProd encFloor encBox)
      encBool := ComputableInPolyTime.allWith t B (computable_doors.comp F)
  exact computable_and.comp ((computable_and.comp (a.prod b)).prod (computable_and.comp (c.prod (computable_and.comp
    (d.prod (computable_and.comp ((computable_cellT.comp (B.prod (computable_start.comp F))).prod
      (computable_cellT.comp (B.prod (computable_target.comp F))))))))))

theorem computable_verify (p : Bool × Bool) : ComputableInPolyTime (verify p) (encProd encFloor encCert) encBool := by
  have F := ComputableInPolyTime.fst encFloor encCert
  have B := (ComputableInPolyTime.fst encBox (encList encState)).comp (.snd encFloor _)
  have l := (ComputableInPolyTime.snd encBox (encList encState)).comp (.snd encFloor _)
  have cons : ComputableInPolyTime (fun x : RState × List RState => x.1 :: x.2) (encProd encState (encList encState))
      (encList encState) := by polytime
  have nil : ComputableInPolyTime (fun _ : Floor × Cert => ([] : List Door)) (encProd encFloor encCert) (encList encDoor) :=
    .const []
  have l' : ComputableInPolyTime (fun x : Floor × Cert => (x.1.start, ([] : List Door)) :: x.2.2) (encProd encFloor encCert)
      (encList encState) := cons.comp (((computable_start.comp F).prod nil).prod l)
  have m : ComputableInPolyTime (fun D : List Door => D.map Door.border) (encList encDoor) (encList encBorder) :=
    ComputableInPolyTime.map computable_border
  have nd : ComputableInPolyTime (fun x : Floor × Cert => decide (x.1.doors.map Door.border).Nodup) (encProd encFloor encCert)
      encBool := .decide_nodup (m.comp (computable_doors.comp F))
  have z : ComputableInPolyTime (fun x : Floor × Cert => ((x.1.start, ([] : List Door)) :: x.2.2).zip x.2.2)
      (encProd encFloor encCert) (encList (encProd encState encState)) :=
    (ComputableInPolyTime.zip encState encState).comp (l'.prod l)
  have a : ComputableInPolyTime (fun x : Floor × Cert => (((x.1.start, ([] : List Door)) :: x.2.2).zip x.2.2).all fun q =>
      stepT p (x.1, q)) (encProd encFloor encCert) encBool := ComputableInPolyTime.allWith (computable_stepT p) F z
  have t : ComputableInPolyTime (fun x : Floor × RState => decide (x.2.1 = x.1.target)) (encProd encFloor encState) encBool :=
    computable_eqCell.comp (((ComputableInPolyTime.fst _ _).comp (.snd _ _)).prod (computable_target.comp (.fst _ _)))
  have b : ComputableInPolyTime (fun x : Floor × Cert => ((x.1.start, ([] : List Door)) :: x.2.2).any fun s =>
      decide (s.1 = x.1.target)) (encProd encFloor encCert) encBool := ComputableInPolyTime.anyWith t F l'
  exact computable_and.comp ((computable_and.comp ((computable_boxT.comp (F.prod B)).prod nd)).prod
    (computable_and.comp (a.prod b)))

/-! ### The length of the certificates -/

theorem length_pair {α β : Type*} (e : α ↪ List Bool) (f : β ↪ List Bool) (x : α × β) :
    (encProd e f x).length = 2 * (e x.1).length + 1 + (f x.2).length := by
  simp

theorem length_mem {α : Type*} (e : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  rw [length_encList]
  have := List.single_le_sum (l := l.map fun a => 2 * (e a).length + 1) (by simp) _ (List.mem_map_of_mem h)
  omega

theorem length_list {α : Type*} (e : α ↪ List Bool) (l : List α) : l.length ≤ (encList e l).length := by
  rw [length_encList]
  simpa using List.length_le_sum_of_one_le (l.map fun a => 2 * (e a).length + 1) (by simp)

theorem length_list_le {α : Type*} (e : α ↪ List Bool) {l : List α} {n b : ℕ} (hn : l.length ≤ n)
    (hb : ∀ a ∈ l, (e a).length ≤ b) : (encList e l).length ≤ n * (2 * b + 1) := by
  rw [length_encList]
  have := List.sum_le_length_nsmul (l.map fun a => 2 * (e a).length + 1) (2 * b + 1) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := hb a ha
    omega)
  rw [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ hn)

theorem length_nat_mono {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

theorem length_floor (F : Floor) : (encList encDoor F.doors).length ≤ (encFloor F).length ∧
    (encList encBorder F.walls).length ≤ (encFloor F).length := by
  have h : (encFloor F).length = (encProd (encList encDoor) (encProd (encList encBorder) (encProd encPoint encPoint))
    (F.doors, (F.walls, (F.start, F.target)))).length := rfl
  rw [h, length_pair, length_pair]
  constructor <;> simp only <;> omega

theorem length_border (b : Border) : (encNat b.x).length ≤ (encBorder b).length ∧
    (encNat b.y).length ≤ (encBorder b).length := by
  have h : (encBorder b).length = (encProd encBool (encProd encNat encNat) (b.vertical, (b.x, b.y))).length := rfl
  rw [h, length_pair, length_pair]
  constructor <;> simp only <;> omega

/-- The bound for the length of the certificates. -/
noncomputable def bound : Polynomial ℕ :=
  2 * (9 * .X + 4) + 1 + .X * .X * (.X + 1) * (2 * (2 * (3 * .X + 1) + 1 + .X * (2 * .X + 1)) + 1)

theorem length_cert {F : Floor} {B : Box} {l : List RState} (hB : BoxOk F B)
    (h1 : l.length ≤ F.walls.length * F.walls.length * (F.doors.length + 1))
    (h2 : ∀ s ∈ l, InBoxCell B s.1 ∧ s.2.Nodup ∧ s.2 ⊆ F.doors) :
    (encCert (B, l)).length ≤ bound.eval (encFloor F).length := by
  obtain ⟨d1, w1⟩ := length_floor F
  have w2 := (length_list encBorder F.walls).trans w1
  have d2 := (length_list encDoor F.doors).trans d1
  have wb := fun b hb => (length_mem encBorder (l := F.walls) (a := b) hb).trans w1
  obtain ⟨b1, b2, b3, b4, -⟩ := hB
  obtain ⟨c1, c2⟩ := b3 _ le_rfl b1
  obtain ⟨-, c3⟩ := b4 _ le_rfl b2
  have x0 := (length_border _).1.trans (wb _ c1)
  have y0 := (length_border _).2.trans (wb _ c1)
  have y1 := (length_border _).2.trans (wb _ c2)
  have x1 := (length_border _).1.trans (wb _ c3)
  simp only at x0 y0 x1 y1
  generalize (encFloor F).length = N at *
  have hs : ∀ s ∈ l, (encState s).length ≤ 2 * (3 * N + 1) + 1 + N * (2 * N + 1) := by
    intro s hs
    obtain ⟨⟨i1, i2, i3, i4⟩, i5, i6⟩ := h2 s hs
    have q1 := (length_nat_mono i2.le).trans x1
    have q2 := (length_nat_mono i4.le).trans y1
    have q3 := length_list_le encDoor (l := s.2) (n := N) (b := N) ((i5.subperm i6).length_le.trans d2)
      fun d hd => (length_mem encDoor (i6 hd)).trans d1
    have e : (encState s).length = 2 * (2 * (encNat s.1.1).length + 1 + (encNat s.1.2).length) + 1 +
        (encList encDoor s.2).length := by
      rw [length_pair]; congr 3; exact length_pair _ _ _
    omega
  have h3 : l.length ≤ N * N * (N + 1) := h1.trans (Nat.mul_le_mul (Nat.mul_le_mul w2 w2) (Nat.succ_le_succ d2))
  have h4 := length_list_le encState h3 hs
  have e : (encCert (B, l)).length = 2 * (2 * (2 * (encNat B.1.1).length + 1 + (encNat B.1.2).length) + 1 +
      (2 * (encNat B.2.1).length + 1 + (encNat B.2.2).length)) + 1 + (encList encState l).length := by
    simp only [length_pair]
  have e' : bound.eval N = 2 * (9 * N + 4) + 1 + N * N * (N + 1) * (2 * (2 * (3 * N + 1) + 1 + N * (2 * N + 1)) + 1) := by
    simp [bound]
  rw [e, e']
  omega

/-! ### Membership in NP -/

theorem solvable_mem_NP (p : Bool × Bool) : {F : Floor | F.Valid ∧ F.Solvable (actSet p)} ∈ NP encFloor := by
  refine mem_NP_of_check certDecoder (verify p) (computable_verify p) bound ?_ ?_
  · rintro F ⟨B, l⟩ h
    obtain ⟨h1, h2, h3, h4⟩ := verify_iff.1 h
    exact ⟨⟨enclosed_iff.2 ⟨B, h1⟩, h2⟩, solvable_of_chain h2 h3 h4⟩
  · rintro F ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨B, hB⟩ := enclosed_iff.1 h1
    obtain ⟨l, h4, h5, h6, h7⟩ := solvable_iff_chain hB h2 h3
    exact ⟨(B, l), verify_iff.2 ⟨hB, h2, h4, h5⟩, length_cert hB h6 h7⟩

theorem actSet_push : actSet (true, false) = {.push} := by ext a; simp [actSet]

theorem actSet_pull : actSet (false, true) = {.pull} := by ext a; simp [actSet]

theorem actSet_both : actSet (true, true) = {.push, .pull} := by ext a; simp [actSet]

theorem pushOpenDoors_mem : PushOpenDoors ∈ NP encFloor := by
  have := solvable_mem_NP (true, false); rwa [actSet_push] at this

theorem pullOpenDoors_mem : PullOpenDoors ∈ NP encFloor := by
  have := solvable_mem_NP (false, true); rwa [actSet_pull] at this

theorem pushPullOpenDoors_mem : PushPullOpenDoors ∈ NP encFloor := by
  have := solvable_mem_NP (true, true); rwa [actSet_both] at this

theorem computable_legalT : ComputableInPolyTime legalT (encList encDoor) encBool := by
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
  have eq : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 = x.2)) (encProd encUnary encUnary) encBool := by polytime
  have t : ComputableInPolyTime (fun x : (Door × ℕ) × (Door × ℕ) => decide (x.1.2 = x.2.2) ||
      !squareConflict ((x.1.1.toThreshold, x.1.1.toOrientation.side), (x.2.1.toThreshold, x.2.1.toOrientation.side)))
      (encProd (encProd encDoor encUnary) (encProd encDoor encUnary)) encBool := by
    have a := (ComputableInPolyTime.fst encDoor encUnary).comp (.fst _ (encProd encDoor encUnary))
    have i := (ComputableInPolyTime.snd encDoor encUnary).comp (.fst _ (encProd encDoor encUnary))
    have b := (ComputableInPolyTime.fst encDoor encUnary).comp (.snd (encProd encDoor encUnary) _)
    have j := (ComputableInPolyTime.snd encDoor encUnary).comp (.snd (encProd encDoor encUnary) _)
    exact computable_or.comp ((eq.comp (i.prod j)).prod (computable_not.comp (computable_squareConflict.comp
      (((T.comp a).prod (S.comp a)).prod ((T.comp b).prod (S.comp b))))))
  have z := ComputableInPolyTime.zipIdx encDoor
  have u : ComputableInPolyTime (fun x : List Door × (Door × ℕ) => x.1.zipIdx.all fun b => decide (x.2.2 = b.2) ||
      !squareConflict ((x.2.1.toThreshold, x.2.1.toOrientation.side), (b.1.toThreshold, b.1.toOrientation.side)))
      (encProd (encList encDoor) (encProd encDoor encUnary)) encBool :=
    ComputableInPolyTime.allWith t (.snd _ _) (z.comp (.fst _ _))
  exact ComputableInPolyTime.allWith u .id' z

theorem pushOpenDoors_legal_mem : {F | F ∈ PushOpenDoors ∧ F.LegalSquared} ∈ NP encFloor := by
  refine mem_NP_of_check certDecoder (fun x => legalT x.1.doors && verify (true, false) x)
    (computable_and.comp ((computable_legalT.comp (computable_doors.comp (.fst _ _))).prod (computable_verify _))) bound ?_ ?_
  · rintro F ⟨B, l⟩ h
    obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2, h3, h4⟩ := verify_iff.1 h
    have h5 := solvable_of_chain h2 h3 h4
    rw [actSet_push] at h5
    exact ⟨⟨⟨enclosed_iff.2 ⟨B, h1⟩, h2⟩, h5⟩, legalT_iff.1 h0⟩
  · rintro F ⟨⟨⟨h1, h2⟩, h3⟩, h0⟩
    obtain ⟨B, hB⟩ := enclosed_iff.1 h1
    rw [← actSet_push] at h3
    obtain ⟨l, h4, h5, h6, h7⟩ := solvable_iff_chain hB h2 h3
    exact ⟨(B, l), Bool.and_eq_true_iff.2 ⟨legalT_iff.2 h0, verify_iff.2 ⟨hB, h2, h4, h5⟩⟩, length_cert hB h6 h7⟩

end Motion

end Doors
