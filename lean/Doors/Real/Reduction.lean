import Doors.Real.WiringOk
import Doors.Real.Membership
import Doors.Drawing

/-!
# The reduction for Theorem 6.7
-/

namespace Doors.Real

open Cslib.Complexity Turing.MultiTapeTM

namespace Wiring

/-- The drawing with the number of vertices taken from the list of bars. -/
def listDrawing (I : DrawnETRInv) : DrawnGraph :=
  ⟨⟨List.range I.bars.length, I.system.incidenceGraph.edges⟩, I.bars, I.columns⟩

/-- The input is a constraint system with a correct drawing. -/
def check (I : DrawnETRInv) : Bool :=
  (decide (I.bars.length = I.system.numVars + I.system.constraintVars.length) &&
    I.system.constraintVars.all fun c => c.all fun x => decide (x < I.system.numVars)) && (listDrawing I).test

theorem check_iff {I : DrawnETRInv} : check I = true ↔ I.system.Valid ∧ (drawing I).IsVisibilityDrawing := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, DrawnGraph.test_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h2, ?_⟩
    rw [listDrawing, h1] at h3
    exact h3
  · rintro ⟨h1, h2⟩
    have h := size_eq h2
    refine ⟨⟨h, h1⟩, ?_⟩
    rw [listDrawing, show I.bars.length = _ from h]
    exact h2

/-- An instance without a solution: a triangle twice in the same place. -/
def noInstance : Instance := ⟨[(⟨(0, 0), (1, 0), (0, 1)⟩, (0, 0)), (⟨(0, 0), (1, 0), (0, 1)⟩, (0, 0))], []⟩

theorem noInstance_not_mem : noInstance ∉ RealTriangularDoorPlacement := by
  rintro ⟨-, v, θ, hv, hd⟩
  have h0 := hv (0 : Fin 2)
  have h1 := hv (1 : Fin 2)
  have e0 : v (0 : Fin 2) = 0 := by
    simp [noInstance] at h0
    exact Prod.ext (le_antisymm h0.2.1 h0.1) (le_antisymm h0.2.2.2 h0.2.2.1)
  have e1 : v (1 : Fin 2) = 0 := by
    simp [noInstance] at h1
    exact Prod.ext (le_antisymm h1.2.1 h1.1) (le_antisymm h1.2.2.2 h1.2.2.1)
  have := hd (i := .inl (0 : Fin 2)) (j := .inl (1 : Fin 2)) (by
    intro h
    have := congrArg Fin.val (Sum.inl.inj h)
    simp at this)
  simp only [Instance.arrangement, e0, e1] at this
  have r : RightIsosceles ((shiftItem ((⟨(0, 0), (1, 0), (0, 1)⟩ : Triangle), (0, 0))).corners 0 0) :=
    shiftItem_rightIsosceles (by decide) 0 0
  have n := tri_nonempty_interior r
  have e : shifted (⟨(0, 0), (1, 0), (0, 1)⟩ : Triangle) (0 : Plane) =
      tri ((shiftItem ((⟨(0, 0), (1, 0), (0, 1)⟩ : Triangle), (0, 0))).corners 0 0) :=
    shifted_eq ((⟨(0, 0), (1, 0), (0, 1)⟩ : Triangle), (0, 0)) 0
  have k : Disjoint (interior (shifted (⟨(0, 0), (1, 0), (0, 1)⟩ : Triangle) (0 : Plane)))
      (interior (shifted (⟨(0, 0), (1, 0), (0, 1)⟩ : Triangle) (0 : Plane))) := this
  rw [e, disjoint_self] at k
  rw [k] at n
  exact Set.not_nonempty_empty n

/-- **The reduction.** -/
def reduce (I : DrawnETRInv) : Instance :=
  if check I = true then layoutInstance (wires I) (gridCols I) (size I) else noInstance

theorem reduce_mem_iff (I : DrawnETRInv) : I ∈ DrawnPlanarETRInv ↔ reduce I ∈ RealTriangularDoorPlacement := by
  unfold reduce
  by_cases h : check I = true
  · obtain ⟨h1, h2⟩ := check_iff.1 h
    rw [ite_eq_left h, layout_iff (good h1 h2) (wires_bounded h2), exists_sat_iff h1 h2]
    exact ⟨fun hI => hI.2.2, fun hI => ⟨h1, h2, hI⟩⟩
  · rw [ite_eq_right h]
    exact iff_of_false (fun hI => h (check_iff.2 ⟨hI.1, hI.2.1⟩)) noInstance_not_mem

/-! ### Encodings -/

/-- Encoding of the tiles. -/
noncomputable def encKind : Kind ↪ List Bool :=
  ((Fintype.equivFin Kind).toEmbedding.trans Fin.valEmbedding).trans encNat

/-- Encoding of wires. -/
enc_structure encWire : Wire where
  a : encNat, b : encNat, col : encNat, lo : encNat, hi : encNat, mid : encNat, pos : encNat, neg : encBool,
  one : encBool, isSum : encBool, ge : encBool

/-- Encoding of an occurrence. -/
abbrev encSlot : ℕ × Bool × ℕ ↪ List Bool := encProd encNat (encProd encBool encNat)

/-- Encoding of constraints. -/
enc_structure encCon : Con where
  c : encNat, slots : (encList encSlot), isSum : encBool, ge : encBool, mn : encNat, mx : encNat, mid : encNat

/-! ### The wires -/

/-- The list of the graph. -/
theorem computable_constraintVars : ComputableInPolyTime (fun I : DrawnETRInv => I.system.constraintVars)
    encDrawnETRInv (encList (encList encNat)) := by
  have h : ComputableInPolyTime ETRInv.constraintVars encETRInv (encList (encList encNat)) := by
    unfold ETRInv.constraintVars
    polytime
  have s : ComputableInPolyTime (fun I : DrawnETRInv => I.system) encDrawnETRInv encETRInv := by polytime
  exact h.comp s

theorem computable_numVars : ComputableInPolyTime (fun I : DrawnETRInv => I.system.numVars) encDrawnETRInv encNat := by
  polytime

theorem computable_bars : ComputableInPolyTime (fun I : DrawnETRInv => I.bars) encDrawnETRInv (encList encBar) := by
  polytime

theorem computable_columns : ComputableInPolyTime (fun I : DrawnETRInv => I.columns) encDrawnETRInv (encList encNat) := by
  polytime

theorem computable_edges : ComputableInPolyTime (fun I : DrawnETRInv => I.system.incidenceGraph.edges) encDrawnETRInv
    (encList (encProd encNat encNat)) := by
  have z := (ComputableInPolyTime.zipIdx (encList encNat)).comp computable_constraintVars
  have h : ComputableInPolyTime (fun x : ℕ × (List ℕ × ℕ) => x.2.1.map fun y => (y, x.1 + x.2.2))
      (encProd encNat (encProd (encList encNat) encUnary)) (encList (encProd encNat encNat)) := by polytime
  exact ComputableInPolyTime.flatMapWithInput z (h.comp ((computable_numVars.comp (.fst _ _)).prod (.snd _ _)))

theorem computable_barOf : ComputableInPolyTime (fun x : DrawnETRInv × ℕ => barOf x.1 x.2)
    (encProd encDrawnETRInv encNat) encBar := by
  have h : ComputableInPolyTime (fun x : List Bar × ℕ => x.1.getD x.2 default) (encProd (encList encBar) encNat) encBar := by
    polytime
  exact h.comp ((computable_bars.comp (.fst _ _)).prod (.snd _ _))

theorem computable_count : ComputableInPolyTime List.length (encList encNat) encNat :=
  ComputableInPolyTime.unary_to_binary.comp (.length_list encNat)

theorem computable_row : ComputableInPolyTime (fun x : DrawnETRInv × ℕ => row x.1 x.2)
    (encProd encDrawnETRInv encNat) encNat := by
  have t : ComputableInPolyTime (fun x : (Bar × ℕ) × (Bar × ℕ) => decide (x.1.1.height < x.2.1.height ∨
      x.1.1.height = x.2.1.height ∧ x.1.2 < x.2.2)) (encProd (encProd encBar encNat) (encProd encBar encNat)) encBool := by
    polytime
  have r : ComputableInPolyTime (fun x : DrawnETRInv × ℕ => List.range x.1.bars.length)
      (encProd encDrawnETRInv encNat) (encList encNat) :=
    ComputableInPolyTime.range_binary.comp ((ComputableInPolyTime.length_list encBar).comp (computable_bars.comp (.fst _ _)))
  have i : ComputableInPolyTime (fun x : (DrawnETRInv × ℕ) × ℕ => x.1.1) (encProd (encProd encDrawnETRInv encNat) encNat)
      encDrawnETRInv := (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have v : ComputableInPolyTime (fun x : (DrawnETRInv × ℕ) × ℕ => x.1.2) (encProd (encProd encDrawnETRInv encNat) encNat)
      encNat := (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have u : ComputableInPolyTime (fun x : (DrawnETRInv × ℕ) × ℕ => x.2) (encProd (encProd encDrawnETRInv encNat) encNat)
      encNat := .snd _ _
  exact computable_count.comp (ComputableInPolyTime.filterWithInput r
    (t.comp (((computable_barOf.comp (i.prod u)).prod u).prod ((computable_barOf.comp (i.prod v)).prod v))))

theorem computable_rank : ComputableInPolyTime (fun x : DrawnETRInv × ℕ => rank x.1 x.2)
    (encProd encDrawnETRInv encNat) encNat := by
  have h : ComputableInPolyTime (fun x : List ℕ × ℕ => (x.1.filter fun y => decide (y < x.2)).length)
      (encProd (encList encNat) encNat) encNat := by polytime
  exact h.comp ((computable_columns.comp (.fst _ _)).prod (.snd _ _))

theorem computable_wireCol : ComputableInPolyTime (fun x : DrawnETRInv × ((ℕ × ℕ) × ℕ) => wireCol x.1 x.2.1.1 x.2.1.2 x.2.2)
    (encProd encDrawnETRInv (encProd (encProd encNat encNat) encNat)) encNat := by
  have g : ComputableInPolyTime (fun x : (List (ℕ × ℕ) × List ℕ) × (ℕ × ℕ) => x.1.2.getD (x.1.1.idxOf x.2) 0)
      (encProd (encProd (encList (encProd encNat encNat)) (encList encNat)) (encProd encNat encNat)) encNat := by polytime
  have i := ComputableInPolyTime.fst encDrawnETRInv (encProd (encProd encNat encNat) encNat)
  have e := (ComputableInPolyTime.fst (encProd encNat encNat) encNat).comp (.snd encDrawnETRInv _)
  have j := (ComputableInPolyTime.snd (encProd encNat encNat) encNat).comp (.snd encDrawnETRInv _)
  have a := g.comp (((computable_edges.comp i).prod (computable_columns.comp i)).prod e)
  have f : ComputableInPolyTime (fun x : ℕ × ℕ => 4 * x.1 + x.2 + 1) (encProd encNat encNat) encNat := by polytime
  exact f.comp ((computable_rank.comp (i.prod a)).prod j)

theorem computable_left : ComputableInPolyTime (fun x : DrawnETRInv × ℕ => left x.1 x.2)
    (encProd encDrawnETRInv encNat) encNat := by
  have f : ComputableInPolyTime (fun x : ℕ => 4 * x) encNat encNat := by polytime
  have g : ComputableInPolyTime (fun b : Bar => b.left) encBar encNat := by polytime
  exact f.comp (computable_rank.comp ((ComputableInPolyTime.fst _ _).prod (g.comp computable_barOf)))

theorem computable_right : ComputableInPolyTime (fun x : DrawnETRInv × ℕ => right x.1 x.2)
    (encProd encDrawnETRInv encNat) encNat := by
  have f : ComputableInPolyTime (fun x : ℕ => 4 * x) encNat encNat := by polytime
  have g : ComputableInPolyTime (fun b : Bar => b.right + 1) encBar encNat := by polytime
  exact f.comp (computable_rank.comp ((ComputableInPolyTime.fst _ _).prod (g.comp computable_barOf)))

/-- Encoding of the sums. -/
abbrev encSum : ((ℕ × ℕ) × ℕ) × Bool ↪ List Bool := encProd (encProd (encProd encNat encNat) encNat) encBool

/-- Encoding of the products. -/
abbrev encPrd : (ℕ × ℕ) × Bool ↪ List Bool := encProd (encProd encNat encNat) encBool

theorem computable_sums : ComputableInPolyTime sums encDrawnETRInv (encList encSum) := by
  have h : ComputableInPolyTime (fun S : ETRInv => (S.addLe.map fun c => (c, false)) ++ S.addGe.map fun c => (c, true))
      encETRInv (encList encSum) := by polytime
  have s : ComputableInPolyTime (fun I : DrawnETRInv => I.system) encDrawnETRInv encETRInv := by polytime
  exact h.comp s

theorem computable_prods : ComputableInPolyTime prods encDrawnETRInv (encList encPrd) := by
  have h : ComputableInPolyTime (fun S : ETRInv => (S.mulLe.map fun c => (c, false)) ++ S.mulGe.map fun c => (c, true))
      encETRInv (encList encPrd) := by polytime
  have s : ComputableInPolyTime (fun I : DrawnETRInv => I.system) encDrawnETRInv encETRInv := by polytime
  exact h.comp s

theorem computable_low : ComputableInPolyTime (fun x : ℕ × ℕ => low x.1 x.2) (encProd encNat encNat) encNat := by
  unfold low; polytime

theorem computable_high : ComputableInPolyTime (fun x : ℕ × ℕ => high x.1 x.2) (encProd encNat encNat) encNat := by
  unfold high; polytime

theorem computable_ones : ComputableInPolyTime (fun I : DrawnETRInv => I.system.one) encDrawnETRInv (encList encNat) := by
  polytime

theorem computable_add : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + x.2) (encProd encNat encNat) encNat := by polytime

theorem computable_sumCon : ComputableInPolyTime (fun x : DrawnETRInv × ((((ℕ × ℕ) × ℕ) × Bool) × ℕ) => sumCon x.1 x.2)
    (encProd encDrawnETRInv (encProd encSum encUnary)) encCon := by
  have i := ComputableInPolyTime.fst encDrawnETRInv (encProd encSum encUnary)
  have t := ComputableInPolyTime.snd encDrawnETRInv (encProd encSum encUnary)
  have x0 : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × Bool) × ℕ => x.1.1.1.1) (encProd encSum encUnary) encNat := by polytime
  have x1 : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × Bool) × ℕ => x.1.1.1.2) (encProd encSum encUnary) encNat := by polytime
  have x2 : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × Bool) × ℕ => x.1.1.2) (encProd encSum encUnary) encNat := by polytime
  have k : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × Bool) × ℕ => x.2) (encProd encSum encUnary) encNat := by polytime
  have b : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × Bool) × ℕ => x.1.2) (encProd encSum encUnary) encBool := by polytime
  have c := computable_add.comp ((computable_add.comp ((computable_numVars.comp i).prod
    (computable_count.comp (computable_ones.comp i)))).prod (k.comp t))
  have a (j : ℕ) {f : (((ℕ × ℕ) × ℕ) × Bool) × ℕ → ℕ} (hf : ComputableInPolyTime f (encProd encSum encUnary) encNat) :=
    computable_wireCol.comp (i.prod (((hf.comp t).prod c).prod (.const j)))
  have mn := computable_low.comp ((a 0 x0).prod (computable_low.comp ((a 1 x1).prod (a 2 x2))))
  have mx := computable_high.comp ((a 0 x0).prod (computable_high.comp ((a 1 x1).prod (a 2 x2))))
  have m : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.1.1.1 + x.1.1.2 + x.1.2 - x.2.1 - x.2.2)
      (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)) encNat := by polytime
  have mid := m.comp ((((a 0 x0).prod (a 1 x1)).prod (a 2 x2)).prod (mn.prod mx))
  have sl : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × Bool) × ℕ =>
      ([(x.1.1.1.1, x.1.2, 0), (x.1.1.1.2, x.1.2, 1), (x.1.1.2, !x.1.2, 2)] : List (ℕ × Bool × ℕ)))
      (encProd encSum encUnary) (encList encSlot) := by polytime
  exact encCon_mk_polyTime c (sl.comp t) (.const true) (b.comp t) mn mx mid

theorem computable_prodCon : ComputableInPolyTime (fun x : DrawnETRInv × (((ℕ × ℕ) × Bool) × ℕ) => prodCon x.1 x.2)
    (encProd encDrawnETRInv (encProd encPrd encUnary)) encCon := by
  have i := ComputableInPolyTime.fst encDrawnETRInv (encProd encPrd encUnary)
  have t := ComputableInPolyTime.snd encDrawnETRInv (encProd encPrd encUnary)
  have x0 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × Bool) × ℕ => x.1.1.1) (encProd encPrd encUnary) encNat := by polytime
  have x1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × Bool) × ℕ => x.1.1.2) (encProd encPrd encUnary) encNat := by polytime
  have k : ComputableInPolyTime (fun x : ((ℕ × ℕ) × Bool) × ℕ => x.2) (encProd encPrd encUnary) encNat := by polytime
  have b : ComputableInPolyTime (fun x : ((ℕ × ℕ) × Bool) × ℕ => x.1.2) (encProd encPrd encUnary) encBool := by polytime
  have cs : ComputableInPolyTime List.length (encList encSum) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.length_list encSum)
  have c := computable_add.comp ((computable_add.comp ((computable_numVars.comp i).prod
    (computable_add.comp ((computable_count.comp (computable_ones.comp i)).prod (cs.comp (computable_sums.comp i)))))).prod
      (k.comp t))
  have a (j : ℕ) {f : ((ℕ × ℕ) × Bool) × ℕ → ℕ} (hf : ComputableInPolyTime f (encProd encPrd encUnary) encNat) :=
    computable_wireCol.comp (i.prod (((hf.comp t).prod c).prod (.const j)))
  have mn := computable_low.comp ((a 0 x0).prod (a 2 x1))
  have mx := computable_high.comp ((a 0 x0).prod (a 2 x1))
  have m : ComputableInPolyTime (fun x : ℕ => x + 1) encNat encNat := by polytime
  have sl : ComputableInPolyTime (fun x : ((ℕ × ℕ) × Bool) × ℕ =>
      ([(x.1.1.1, x.1.2, 0), (x.1.1.2, x.1.2, 2)] : List (ℕ × Bool × ℕ))) (encProd encPrd encUnary) (encList encSlot) := by
    polytime
  exact encCon_mk_polyTime c (sl.comp t) (.const false) (b.comp t) mn mx (m.comp mn)

theorem computable_cons : ComputableInPolyTime cons encDrawnETRInv (encList encCon) :=
  (ComputableInPolyTime.listAppend encCon).comp
    ((ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encSum).comp computable_sums) computable_sumCon).prod
      (ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encPrd).comp computable_prods) computable_prodCon))

theorem computable_mkWire : ComputableInPolyTime (fun x : (DrawnETRInv × Con) × (ℕ × Bool × ℕ) => mkWire x.1.1 x.1.2 x.2)
    (encProd (encProd encDrawnETRInv encCon) encSlot) encWire := by
  have i := (ComputableInPolyTime.fst encDrawnETRInv encCon).comp (.fst _ encSlot)
  have d := (ComputableInPolyTime.snd encDrawnETRInv encCon).comp (.fst _ encSlot)
  have s := ComputableInPolyTime.snd (encProd encDrawnETRInv encCon) encSlot
  have x : ComputableInPolyTime (fun s : ℕ × Bool × ℕ => s.1) encSlot encNat := .fst _ _
  have b : ComputableInPolyTime (fun s : ℕ × Bool × ℕ => s.2.1) encSlot encBool := by polytime
  have j : ComputableInPolyTime (fun s : ℕ × Bool × ℕ => s.2.2) encSlot encNat := by polytime
  have c : ComputableInPolyTime (fun d : Con => d.c) encCon encNat := by polytime
  have mn : ComputableInPolyTime (fun d : Con => d.mn) encCon encNat := by polytime
  have mx : ComputableInPolyTime (fun d : Con => d.mx) encCon encNat := by polytime
  have mid : ComputableInPolyTime (fun d : Con => d.mid) encCon encNat := by polytime
  have sm : ComputableInPolyTime (fun d : Con => d.isSum) encCon encBool := by polytime
  have ge : ComputableInPolyTime (fun d : Con => d.ge) encCon encBool := by polytime
  have a := computable_wireCol.comp (i.prod (((x.comp s).prod (c.comp d)).prod (j.comp s)))
  have p : ComputableInPolyTime (fun x : ℕ × (ℕ × ℕ) => if x.1 = x.2.1 then 0 else if x.1 = x.2.2 then 2 else 1)
      (encProd encNat (encProd encNat encNat)) encNat := by polytime
  have mem : ComputableInPolyTime (fun x : ℕ × List ℕ => decide (x.1 ∈ x.2)) (encProd encNat (encList encNat))
      encBool := by polytime
  exact encWire_mk_polyTime (computable_row.comp (i.prod (x.comp s))) (computable_row.comp (i.prod (c.comp d))) a
    (computable_left.comp (i.prod (x.comp s))) (computable_right.comp (i.prod (x.comp s))) (mid.comp d)
    (p.comp (a.prod ((mn.comp d).prod (mx.comp d)))) (b.comp s) (mem.comp ((x.comp s).prod (computable_ones.comp i)))
    (sm.comp d) (ge.comp d)

theorem computable_wires : ComputableInPolyTime wires encDrawnETRInv (encList encWire) := by
  have sl : ComputableInPolyTime (fun d : Con => d.slots) encCon (encList encSlot) := by polytime
  exact ComputableInPolyTime.flatMapWithInput computable_cons
    (ComputableInPolyTime.mapWithInput (sl.comp (.snd _ _)) computable_mkWire)

/-! ### The tiles -/

/-- Encoding of a wire with a cell. -/
abbrev encWC : Wire × (ℕ × ℕ) ↪ List Bool := encProd encWire (encProd encNat encNat)

theorem computable_conTile : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => conTile x.1 x.2.1) encWC encKind := by
  have t1 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.2.1 = x.1.col)) encWC encBool := by polytime
  have t2 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.1.pos = 1)) encWC encBool := by polytime
  have t3 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.2.1 = x.1.mid)) encWC encBool := by polytime
  have t4 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => x.1.isSum) encWC encBool := by polytime
  have t5 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.1.col < x.2.1 ∧ x.2.1 < x.1.mid)) encWC encBool := by
    polytime
  have t6 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.1.mid < x.2.1 ∧ x.2.1 < x.1.col)) encWC encBool := by
    polytime
  have u : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.1.a < x.1.b)) encWC encBool := by polytime
  have g : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => x.1.ge) encWC encBool := by polytime
  have p : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.1.pos = 0)) encWC encBool := by polytime
  have k1 : ComputableInPolyTime (fun x : Bool × Bool => Kind.sum x.1 x.2) (encProd encBool encBool) encKind := .of_finite _
  have k2 : ComputableInPolyTime (fun x : Bool × Bool => Kind.turn x.1 x.2) (encProd encBool encBool) encKind := .of_finite _
  have k3 : ComputableInPolyTime Kind.inv encBool encKind := .of_finite _
  have r := t1.ite (t2.ite (k1.comp (u.prod g)) (k2.comp (u.prod p))) (t3.ite (t4.ite (.const .empty) (k3.comp g))
    (t5.ite (.const (.straight .R)) (t6.ite (.const (.straight .L)) (.const .empty))))
  refine (congrArg (fun f => ComputableInPolyTime f encWC encKind) (funext fun x => ?_)).mpr r
  simp only [conTile, Function.comp_apply, decide_eq_true_eq]

theorem computable_tileOf : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => tileOf x.1 x.2.1 x.2.2) encWC encKind := by
  have t1 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.2.2 = x.1.a)) encWC encBool := by polytime
  have t2 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.2.1 = x.1.col)) encWC encBool := by polytime
  have t3 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.2.1 = x.1.lo)) encWC encBool := by polytime
  have t4 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.2.1 = x.1.hi)) encWC encBool := by polytime
  have t5 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.2.2 = x.1.b)) encWC encBool := by polytime
  have t6 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.1.a < x.2.2 ∧ x.2.2 < x.1.b)) encWC encBool := by
    polytime
  have t7 : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.1.b < x.2.2 ∧ x.2.2 < x.1.a)) encWC encBool := by
    polytime
  have u : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => decide (x.1.a < x.1.b)) encWC encBool := by polytime
  have n : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => x.1.neg) encWC encBool := by polytime
  have o : ComputableInPolyTime (fun x : Wire × (ℕ × ℕ) => x.1.one) encWC encBool := by polytime
  have k1 : ComputableInPolyTime (fun x : Bool × Bool => Kind.port x.1 x.2) (encProd encBool encBool) encKind := .of_finite _
  have k2 : ComputableInPolyTime Kind.leftCap encBool encKind := .of_finite _
  have r := t1.ite (t2.ite (k1.comp (u.prod n)) (t3.ite (k2.comp o) (t4.ite (.const .rightCap) (.const .empty))))
    (t5.ite computable_conTile (t2.ite (t6.ite (.const (.straight .U)) (t7.ite (.const (.straight .D)) (.const .empty)))
      (.const .empty)))
  refine (congrArg (fun f => ComputableInPolyTime f encWC encKind) (funext fun x => ?_)).mpr r
  simp only [tileOf, Function.comp_apply, decide_eq_true_eq]

/-- Encoding of wires with a cell. -/
abbrev encWsC : List Wire × (ℕ × ℕ) ↪ List Bool := encProd (encList encWire) (encProd encNat encNat)

/-- The kinds of the tiles that the wires need. -/
theorem tileAt_eq_head (W : List Wire) (c r : ℕ) : tileAt W c r =
    (((W.map fun w => tileOf w c r).filter fun k => decide (k ≠ .empty)) ++
      [if (W.any fun w => decide (r = w.a ∧ w.lo < c ∧ c < w.hi)) = true then Kind.belt else .empty]).headD .empty := by
  unfold tileAt
  induction W with
  | nil => simp
  | cons w W ih =>
    by_cases h : tileOf w c r ≠ .empty
    · rw [List.find?_cons_of_pos (by simpa using h), List.map_cons, List.filter_cons_of_pos (by simpa using h)]
      rfl
    · have h' : tileOf w c r = .empty := not_not.1 h
      rw [List.find?_cons_of_neg (by simpa using h'), List.map_cons, List.filter_cons_of_neg (by simpa using h')]
      by_cases h2 : ∃ w ∈ W, tileOf w c r ≠ .empty
      · obtain ⟨v, hv, h2⟩ := h2
        have hs : (W.find? fun w => decide (tileOf w c r ≠ .empty)).isSome := by
          rw [List.find?_isSome]; exact ⟨v, hv, by simpa using h2⟩
        obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 hs
        rw [hv'] at ih ⊢
        have ne : ((W.map fun w => tileOf w c r).filter fun k => decide (k ≠ .empty)) ≠ [] := by
          intro e
          have := List.filter_eq_nil_iff.1 e _ (List.mem_map_of_mem hv)
          exact h2 (by simpa using this)
        obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil ne
        rw [e] at ih ⊢
        exact ih
      · push Not at h2
        have e1 : (W.find? fun w => decide (tileOf w c r ≠ .empty)) = none := by
          rw [List.find?_eq_none]; intro w hw; simp [h2 w hw]
        have e2 : ((W.map fun w => tileOf w c r).filter fun k => decide (k ≠ .empty)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro k hk
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hk
          simp [h2 w hw]
        rw [e1, e2]
        rfl

theorem computable_tileAt : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) => tileAt x.1 x.2.1 x.2.2) encWsC encKind := by
  have ws := ComputableInPolyTime.fst (encList encWire) (encProd encNat encNat)
  have t : ComputableInPolyTime (fun x : (List Wire × (ℕ × ℕ)) × Wire => tileOf x.2 x.1.2.1 x.1.2.2)
      (encProd encWsC encWire) encKind :=
    computable_tileOf.comp ((ComputableInPolyTime.snd _ _).prod ((ComputableInPolyTime.snd _ _).comp (.fst _ _)))
  have m : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) => x.1.map fun w => tileOf w x.2.1 x.2.2) encWsC
      (encList encKind) := ComputableInPolyTime.mapWithInput ws t
  have f : ComputableInPolyTime (fun k : Kind => decide (k ≠ .empty)) encKind encBool := .of_finite _
  have m' : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) => (x.1.map fun w => tileOf w x.2.1 x.2.2).filter
      fun k => decide (k ≠ .empty)) encWsC (encList encKind) := ComputableInPolyTime.filterWithInput m (f.comp (.snd _ _))
  have b : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) =>
      x.1.any fun w => decide (x.2.2 = w.a ∧ w.lo < x.2.1 ∧ x.2.1 < w.hi)) encWsC encBool := by polytime
  have e := b.ite (ComputableInPolyTime.const (encOut := encKind) Kind.belt)
    (ComputableInPolyTime.const (encOut := encKind) Kind.empty)
  have one : ComputableInPolyTime (fun k : Kind => [k]) encKind (encList encKind) := .of_finite _
  have hd : ComputableInPolyTime (fun l : List Kind => l.headD .empty) (encList encKind) encKind := by
    have : ComputableInPolyTime (fun l : List Kind => l.getD 0 .empty) (encList encKind) encKind := by polytime
    refine (congrArg (fun f => ComputableInPolyTime f _ _) (funext fun l => ?_)).mpr this
    cases l <;> rfl
  have r := hd.comp ((ComputableInPolyTime.listAppend encKind).comp (m'.prod (one.comp e)))
  refine (congrArg (fun f => ComputableInPolyTime f encWsC encKind) (funext fun x => ?_)).mpr r
  exact tileAt_eq_head _ _ _

/-! ### The instance -/

/-- Encoding of a piece of the output, relative to its tile. -/
abbrev encOut : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ) ↪ List Bool :=
  encProd (encProd (encProd encIntBin encIntBin) (encProd encIntBin encIntBin)) (encProd encNat encNat)

/-- The numbers of the pieces of a tile. -/
def outs (k : Kind) : List (((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) :=
  (pieces k).map fun A => (((A.ax, A.ay), (A.lx, A.ly)), (ran A.sx, ran A.sy))

/-- Places a piece. -/
def place (c : ℕ × ℕ) (A : ((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) : Triangle × (ℕ × ℕ) :=
  (⟨(128 * (c.1 : ℤ) + A.1.1.1, 128 * (c.2 : ℤ) + A.1.1.2), (128 * (c.1 : ℤ) + A.1.1.1 + A.1.2.1, 128 * (c.2 : ℤ) + A.1.1.2),
    (128 * (c.1 : ℤ) + A.1.1.1, 128 * (c.2 : ℤ) + A.1.1.2 + A.1.2.2)⟩, A.2)

/-- The pivots of a tile. -/
def outPivots : Kind → List (ℤ × ℤ)
  | .inv ge => [pivot ge]
  | _ => []

/-- Places a turning triangle. -/
def placeHinge (c : ℕ × ℕ) (p : ℤ × ℤ) : Triangle := hingeTriangle (128 * (c.1 : ℤ) + p.1, 128 * (c.2 : ℤ) + p.2)

/-- The cells as pairs of natural numbers. -/
def pairs (C R : ℕ) : List (ℕ × ℕ) := (List.range C).flatMap fun c => (List.range R).map fun r => (c, r)

theorem layoutInstance_eq (W : List Wire) (C R : ℕ) : layoutInstance W C R =
    ⟨(pairs C R).flatMap fun c => (outs (tileAt W c.1 c.2)).map (place c),
      (pairs C R).flatMap fun c => (outPivots (tileAt W c.1 c.2)).map (placeHinge c)⟩ := by
  have g : grid C R = (pairs C R).map fun c => ((c.1 : ℤ), (c.2 : ℤ)) := by
    simp only [grid, pairs, List.map_flatMap, List.map_map]
    rfl
  simp only [layoutInstance, assemble, g, List.flatMap_map]
  congr 1
  · congr 1
    funext c
    simp only [gridKind, Int.toNat_natCast, outs, List.map_map]
    rfl
  · congr 1
    funext c
    simp only [gridKind, Int.toNat_natCast]
    cases tileAt W c.1 c.2 <;> rfl

theorem computable_place : ComputableInPolyTime (fun x : (ℕ × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) => place x.1 x.2)
    (encProd (encProd encNat encNat) encOut) (encProd encTriangle encPoint) := by
  have x0 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) => 128 * (x.1.1 : ℤ) + x.2.1.1.1)
      (encProd (encProd encNat encNat) encOut) encIntBin := by polytime
  have y0 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) => 128 * (x.1.2 : ℤ) + x.2.1.1.2)
      (encProd (encProd encNat encNat) encOut) encIntBin := by polytime
  have lx : ComputableInPolyTime (fun x : (ℕ × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) => x.2.1.2.1)
      (encProd (encProd encNat encNat) encOut) encIntBin := by polytime
  have ly : ComputableInPolyTime (fun x : (ℕ × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) => x.2.1.2.2)
      (encProd (encProd encNat encNat) encOut) encIntBin := by polytime
  have s : ComputableInPolyTime (fun x : (ℕ × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × (ℕ × ℕ)) => x.2.2)
      (encProd (encProd encNat encNat) encOut) encPoint := by polytime
  have ad : ComputableInPolyTime (fun x : ℤ × ℤ => x.1 + x.2) (encProd encIntBin encIntBin) encIntBin := by polytime
  exact (encTriangle_mk_polyTime (x0.prod y0) ((ad.comp (x0.prod lx)).prod y0) (x0.prod (ad.comp (y0.prod ly)))).prod s

theorem computable_placeHinge : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℤ × ℤ) => placeHinge x.1 x.2)
    (encProd (encProd encNat encNat) (encProd encIntBin encIntBin)) encTriangle := by
  have x0 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℤ × ℤ) => 128 * (x.1.1 : ℤ) + x.2.1)
      (encProd (encProd encNat encNat) (encProd encIntBin encIntBin)) encIntBin := by polytime
  have y0 : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℤ × ℤ) => 128 * (x.1.2 : ℤ) + x.2.2)
      (encProd (encProd encNat encNat) (encProd encIntBin encIntBin)) encIntBin := by polytime
  have p : ComputableInPolyTime (fun x : ℤ => x + 11) encIntBin encIntBin := by polytime
  have m : ComputableInPolyTime (fun x : ℤ => x - 11) encIntBin encIntBin := by polytime
  exact encTriangle_mk_polyTime ((m.comp x0).prod (m.comp y0)) ((m.comp x0).prod (p.comp y0)) ((p.comp x0).prod (m.comp y0))

/-- Encoding of wires with the size of the grid. -/
abbrev encGrid : List Wire × (ℕ × ℕ) ↪ List Bool := encProd (encList encWire) (encProd encUnary encUnary)

theorem computable_layoutInstance : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) => layoutInstance x.1 x.2.1 x.2.2)
    encGrid encInstance := by
  have hp : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) => pairs x.2.1 x.2.2) encGrid
      (encList (encProd encNat encNat)) := by
    have c : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) => List.range x.2.1) encGrid (encList encNat) :=
      ComputableInPolyTime.range_binary.comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
    have r : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) => List.range x.2.2) encGrid (encList encNat) :=
      ComputableInPolyTime.range_binary.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
    exact ComputableInPolyTime.flatMapWithInput c (ComputableInPolyTime.mapWithInput (r.comp (.fst _ _))
      (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _)))
  have k : ComputableInPolyTime (fun x : (List Wire × (ℕ × ℕ)) × (ℕ × ℕ) => tileAt x.1.1 x.2.1 x.2.2)
      (encProd encGrid (encProd encNat encNat)) encKind :=
    computable_tileAt.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))
  have o1 : ComputableInPolyTime outs encKind (encList encOut) := .of_finite _
  have o2 : ComputableInPolyTime outPivots encKind (encList (encProd encIntBin encIntBin)) := .of_finite _
  have s1 : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) => (pairs x.2.1 x.2.2).flatMap fun c =>
      (outs (tileAt x.1 c.1 c.2)).map (place c)) encGrid (encList (encProd encTriangle encPoint)) :=
    ComputableInPolyTime.flatMapWithInput hp (ComputableInPolyTime.mapWithInput (o1.comp k)
      (computable_place.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))))
  have s2 : ComputableInPolyTime (fun x : List Wire × (ℕ × ℕ) => (pairs x.2.1 x.2.2).flatMap fun c =>
      (outPivots (tileAt x.1 c.1 c.2)).map (placeHinge c)) encGrid (encList encTriangle) :=
    ComputableInPolyTime.flatMapWithInput hp (ComputableInPolyTime.mapWithInput (o2.comp k)
      (computable_placeHinge.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))))
  refine (congrArg (fun f => ComputableInPolyTime f encGrid encInstance) (funext fun x => ?_)).mpr
    (encInstance_mk_polyTime s1 s2)
  exact layoutInstance_eq _ _ _

theorem computable_check : ComputableInPolyTime check encDrawnETRInv encBool := by
  have and : ComputableInPolyTime (fun x : Bool × Bool => x.1 && x.2) (encProd encBool encBool) encBool := .of_finite _
  have eq : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 = x.2)) (encProd encNat encNat) encBool := by polytime
  have lb := (ComputableInPolyTime.unary_to_binary.comp (.length_list encBar)).comp computable_bars
  have lc := (ComputableInPolyTime.unary_to_binary.comp (.length_list (encList encNat))).comp computable_constraintVars
  have t1 := eq.comp (lb.prod (computable_add.comp (computable_numVars.prod lc)))
  have v : ComputableInPolyTime (fun x : ℕ × List (List ℕ) => x.2.all fun c => c.all fun y => decide (y < x.1))
      (encProd encNat (encList (encList encNat))) encBool := by polytime
  have t2 := v.comp (computable_numVars.prod computable_constraintVars)
  have rg : ComputableInPolyTime (fun I : DrawnETRInv => List.range I.bars.length) encDrawnETRInv (encList encNat) :=
    ComputableInPolyTime.range_binary.comp ((ComputableInPolyTime.length_list encBar).comp computable_bars)
  have gr : ComputableInPolyTime (fun x : List ℕ × List (ℕ × ℕ) => (⟨x.1, x.2⟩ : Graph))
      (encProd (encList encNat) (encList (encProd encNat encNat))) encGraph := by polytime
  have dr := encDrawnGraph_mk_polyTime (gr.comp (rg.prod computable_edges)) computable_bars computable_columns
  exact and.comp ((and.comp (t1.prod t2)).prod (DrawnGraph.computable_test.comp dr))

theorem computable_reduce : ComputableInPolyTime reduce encDrawnETRInv encInstance := by
  have c : ComputableInPolyTime (fun I : DrawnETRInv => gridCols I) encDrawnETRInv encUnary := by
    have f : ComputableInPolyTime (fun l : List ℕ => 4 * l.length + 1) (encList encNat) encUnary := by polytime
    exact f.comp computable_columns
  have r : ComputableInPolyTime (fun I : DrawnETRInv => size I) encDrawnETRInv encUnary :=
    (ComputableInPolyTime.length_list encBar).comp computable_bars
  exact computable_check.ite (computable_layoutInstance.comp (computable_wires.prod (c.prod r))) (.const _)

end Wiring

/-- **Theorem 6.7**, the reduction. -/
theorem realTriangularDoorPlacement_hard (h : ExistsRHard encDrawnETRInv DrawnPlanarETRInv) :
    ExistsRHard encInstance RealTriangularDoorPlacement :=
  PolyTimeReducible.trans h ⟨Wiring.reduce, Wiring.computable_reduce, Wiring.reduce_mem_iff⟩

end Doors.Real
