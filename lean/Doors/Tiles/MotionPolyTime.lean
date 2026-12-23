import Doors.Tiles.MotionBuild
import Doors.Tiles.Reduction
import CslibFrontier.Computability.Complexity.Problems.NCL.Diagram.Word.CompilePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums

/-!
# The reductions of Chapter 4 run in polynomial time
-/

namespace Doors.Tiles

open Turing.MultiTapeTM Cslib.Complexity Cslib.Complexity.NCL

/-! ### The order of the edges -/

theorem infos_eq (w : Word) : ∀ st : Word.State,
    infos st w = w.zipIdx.map fun x => layerInfo (Word.run (w.take x.2) st) x.1 := by
  induction w with
  | nil => intro st; rfl
  | cons sl w ih =>
    intro st
    rw [infos, ih, List.zipIdx_cons, List.map_cons]
    refine congrArg₂ List.cons rfl ?_
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rw [show 0 + 1 + i = i + 1 by omega, List.take_succ_cons]
    rfl

/-- Encoding of an insertion. -/
abbrev encInfo : ℕ × List ℕ ↪ List Bool := encProd encNat (encList encNat)

theorem layerInfo_eq (st : Word.State) (sl : Slice) : layerInfo st sl =
    if sl.data.isSwap then (0, []) else
      (if sl.data.offset + sl.data.inputs.length = 0 then 0
        else st.wires.getD (sl.data.offset + sl.data.inputs.length - 1) 0 + 1,
        (List.range sl.data.outputs.length).map fun j => st.next + j) := by
  cases sl with
  | swap k => rfl
  | gen k a b vs => simp only [layerInfo, Slice.data, List.range'_eq_map_range]; rfl

theorem computable_layerInfo : ComputableInPolyTime (fun x : Word.State × Slice => layerInfo x.1 x.2)
    (encProd Word.encState encSlice) encInfo := by
  have h : ComputableInPolyTime (fun x : Word.State × Slice.Data =>
      ((if x.2.isSwap then (0, []) else
        (if x.2.offset + x.2.inputs.length = 0 then 0
          else x.1.wires.getD (x.2.offset + x.2.inputs.length - 1) 0 + 1,
          (List.range x.2.outputs.length).map fun j => x.1.next + j)) : ℕ × List ℕ))
      (encProd Word.encState Slice.encData) encInfo := by
    polytime
  have e : (fun x : Word.State × Slice => layerInfo x.1 x.2) = _ := funext fun x => layerInfo_eq x.1 x.2
  rw [e]
  exact h.comp ((ComputableInPolyTime.fst _ _).prod
    (Slice.computableInPolyTime_data.comp (.snd _ _)))

theorem computable_infos : ComputableInPolyTime (fun w : Word => infos ⟨[], 0, []⟩ w) encWord
    (encList encInfo) := by
  have e : (fun w : Word => infos ⟨[], 0, []⟩ w) = _ := funext fun w => infos_eq w _
  rw [e]
  have h1 : ComputableInPolyTime (fun x : Word × (Slice × ℕ) => x.1.take x.2.2)
      (encProd encWord (encProd encSlice encUnary)) encWord := by
    unfold encWord; polytime
  have h2 : ComputableInPolyTime (fun x : Word × (Slice × ℕ) => x.2.1)
      (encProd encWord (encProd encSlice encUnary)) encSlice := by polytime
  have h3 : ComputableInPolyTime (fun w : Word => w.zipIdx) encWord (encList (encProd encSlice encUnary)) := by
    unfold encWord; polytime
  exact ComputableInPolyTime.mapWithInput h3
    (computable_layerInfo.comp ((Word.computableInPolyTime_run_empty.comp h1).prod h2))

theorem computable_insertAfter : ComputableInPolyTime (fun x : List ℕ × (ℕ × List ℕ) => insertAfter x.1 x.2)
    (encProd (encList encNat) encInfo) (encList encNat) := by
  unfold insertAfter; polytime

theorem length_insertAfter (T : List ℕ) (i : ℕ × List ℕ) :
    (encList encNat (insertAfter T i)).length =
      (encList encNat T).length + (encList encNat i.2).length := by
  have h : (encList encNat T).length = (encList encNat
      (T.take (if i.1 = 0 then 0 else T.idxOf (i.1 - 1) + 1) ++
        T.drop (if i.1 = 0 then 0 else T.idxOf (i.1 - 1) + 1))).length := by
    rw [List.take_append_drop]
  rw [h, insertAfter, encList_append, encList_append, encList_append]
  simp only [List.length_append]; omega

@[fun_prop]
theorem computable_order : ComputableInPolyTime order encWord (encList encNat) := by
  have hi := computable_infos
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (step := fun (_ : Bool) => insertAfter)
    (encP := encBool) (encA := encInfo) (encL := encList encInfo)
    (ComputableInPolyTime.const false) hi (ComputableInPolyTime.const [])
    (computable_insertAfter.comp ((ComputableInPolyTime.fst (encProd encBool (encList encNat)) encInfo).snd'.prod
      (.snd _ _))) (growth := fun w => (encList encInfo (infos ⟨[], 0, []⟩ w)).length)
    hi.polyBounded_length ?_
  intro w T i hw
  rw [length_insertAfter]
  have h1 := SizedListEncoding.length_elem_le (encA := encInfo) (encL := encList encInfo) _ _ hw
  have h2 : (encList encNat i.2).length ≤ (encInfo i).length := by
    rw [encInfo, length_encProd]; omega
  omega

/-! ### The wires -/

/-- Encoding of a graph with the order of its edges. -/
abbrev encGT : AndOrGraph × List ℕ ↪ List Bool := encProd encAndOrGraph (encList encNat)

/-- Encoding of the numbers of a wire. -/
abbrev encRec : WireRec ↪ List Bool :=
  encProd (encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)) encBool

theorem computable_portVertex (d : Bool) :
    ComputableInPolyTime (fun x : AndOrGraph × ℕ => x.1.portVertex x.2 d) (encProd encAndOrGraph encNat)
      encNat := by
  polytime [AndOrGraph.portVertex]

theorem computable_vertexAt :
    ComputableInPolyTime (fun x : AndOrGraph × ℕ => vertexAt x.1 x.2) (encProd encAndOrGraph encNat)
      (encVertex encNat) := by
  unfold vertexAt; polytime

theorem computable_midCol :
    ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => midCol x.1.1 x.1.2 x.2)
      (encProd encGT encNat) encNat := by
  have h1 : ComputableInPolyTime (fun x : List ℕ × Vertex ℕ => x.2.ports.map fun p => x.1.idxOf p.port.edge)
      (encProd (encList encNat) (encVertex encNat)) (encList encNat) := by
    unfold encVertex; polytime
  have h2 : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => vertexCols x.1.1 x.1.2 x.2)
      (encProd encGT encNat) (encList encNat) :=
    h1.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (computable_vertexAt.comp
      (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))))
  have h3 : ComputableInPolyTime (fun l : List ℕ => (l.find? fun x => l.any (fun y => decide (y < x)) &&
      l.any (fun y => decide (x < y))).getD 0) (encList encNat) encNat := by polytime
  exact h3.comp h2

theorem computable_blueEdge :
    ComputableInPolyTime (fun x : AndOrGraph × ℕ => blueEdge x.1 x.2) (encProd encAndOrGraph encNat)
      encBool := by
  unfold blueEdge; polytime

theorem computable_orVertex :
    ComputableInPolyTime (fun x : AndOrGraph × ℕ => orVertex x.1 x.2) (encProd encAndOrGraph encNat)
      encBool := by
  have h : ComputableInPolyTime (fun v : Vertex ℕ => v.ports.all fun p => decide (p.weight = 2))
      (encVertex encNat) encBool := by
    unfold encVertex; polytime
  exact h.comp computable_vertexAt

theorem computable_wireRecs :
    ComputableInPolyTime (fun x : AndOrGraph × List ℕ => wireRecs x.1 x.2) encGT (encList encRec) := by
  have hr : ComputableInPolyTime (fun x : AndOrGraph × List ℕ => List.range x.2.length) encGT
      (encList encNat) :=
    ComputableInPolyTime.range_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp (.snd encAndOrGraph (encList encNat)))
  have g : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => x.1.1) (encProd encGT encNat)
      encAndOrGraph := (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have t : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => x.1.2) (encProd encGT encNat)
      (encList encNat) := (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have e : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => x.2) (encProd encGT encNat)
      encNat := .snd _ _
  have v (d : Bool) := (computable_portVertex d).comp (g.prod e)
  have m (d : Bool) := computable_midCol.comp ((ComputableInPolyTime.fst encGT encNat).prod (v d))
  have i : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => x.1.2.idxOf x.2)
      (encProd encGT encNat) encNat := by polytime
  exact ComputableInPolyTime.mapWithInput hr
    (((((m false).prod (v false)).prod i).prod ((v true).prod (m true))).prod
      (computable_blueEdge.comp (g.prod e)))

theorem computable_gap : ComputableInPolyTime (fun x : ℕ × ℕ => gap x.1 x.2) (encProd encNat encNat)
    encNat := by
  unfold gap; polytime

theorem computable_toward : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => toward x.1.1 x.1.2 x.2)
    (encProd (encProd encNat encNat) encNat) encNat := by
  unfold toward; polytime

/-- The numbers of a wire that matter for its shape. -/
abbrev encShape : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↪ List Bool :=
  encProd (encProd (encProd encNat encNat) encNat) (encProd encNat encNat)

theorem computable_lineLength : ComputableInPolyTime
    (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => lineLength x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) encShape encNat := by
  have g1 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => gap x.1.1.1 x.1.2) encShape encNat :=
    computable_gap.comp (g := fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => (x.1.1.1, x.1.2)) (by polytime)
  have g2 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => gap x.1.2 x.2.2) encShape encNat :=
    computable_gap.comp (g := fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => (x.1.2, x.2.2)) (by polytime)
  have g3 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => 2 * (x.2.1 - x.1.1.2)) encShape
      encNat := by polytime
  have a : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1 + x.1.2 + x.2 + 1)
      (encProd (encProd encNat encNat) encNat) encNat := by polytime
  exact a.comp ((g1.prod g3).prod g2)

theorem computable_linePoint : ComputableInPolyTime
    (fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => linePoint x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2.1 x.1.2.2 x.2)
      (encProd encShape encNat) encTile := by
  have a1 : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => gap x.1.1.1.1 x.1.1.2)
      (encProd encShape encNat) encNat :=
    computable_gap.comp (g := fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => (x.1.1.1.1, x.1.1.2)) (by polytime)
  have a2 : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => 2 * (x.1.2.1 - x.1.1.1.2))
      (encProd encShape encNat) encNat := by polytime
  have t1 : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => toward x.1.1.1.1 x.1.1.2 x.2)
      (encProd encShape encNat) encNat :=
    computable_toward.comp (g := fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => ((x.1.1.1.1, x.1.1.2), x.2))
      (by polytime)
  have sub2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1 - x.1.2 - x.2)
      (encProd (encProd encNat encNat) encNat) encNat := by polytime
  have j : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => x.2)
      (encProd encShape encNat) encNat := .snd _ _
  have ends : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => (x.1.1.2, x.1.2.2))
      (encProd encShape encNat) (encProd encNat encNat) := by polytime
  have t2 := computable_toward.comp (ends.prod (sub2.comp ((j.prod a1).prod a2)))
  have c : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => x.1.1.2)
      (encProd encShape encNat) encNat := by polytime
  have s2 : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => 2 * x.1.1.1.2)
      (encProd encShape encNat) encNat := by polytime
  have d2 : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => 2 * x.1.2.1)
      (encProd encShape encNat) encNat := by polytime
  have up : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1 + (x.1.2 - x.2))
      (encProd (encProd encNat encNat) encNat) encNat := by polytime
  have le : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 ≤ x.2)) (encProd encNat encNat) encBool := by
    polytime
  have add : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + x.2) (encProd encNat encNat) encNat := by polytime
  have r := (le.comp (j.prod a1)).ite (t1.prod s2) ((le.comp (j.prod (add.comp (a1.prod a2)))).ite
    (c.prod (up.comp ((s2.prod j).prod a1))) (t2.prod d2))
  refine (congrArg (fun f => ComputableInPolyTime f (encProd encShape encNat) encTile)
    (funext fun x => ?_)).mpr r
  simp only [linePoint, Function.comp_apply, decide_eq_true_eq]

theorem computable_recLine :
    ComputableInPolyTime (fun x : ℕ × WireRec => recLine x.1 x.2) (encProd encUnary encRec)
      (encList encTile) := by
  have sh : ComputableInPolyTime (fun x : ℕ × WireRec => x.2.1) (encProd encUnary encRec) encShape :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have h0 : ComputableInPolyTime (fun x : ℕ × WireRec => List.range x.1) (encProd encUnary encRec)
      (encList encNat) := ComputableInPolyTime.range_binary.comp (.fst _ _)
  have lt : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 < x.2)) (encProd encNat encNat) encBool := by
    polytime
  have h1 : ComputableInPolyTime (fun x : ℕ × WireRec => (List.range x.1).filter fun j =>
      decide (j < lineLength x.2.1.1.1.1 x.2.1.1.1.2 x.2.1.1.2 x.2.1.2.1 x.2.1.2.2))
      (encProd encUnary encRec) (encList encNat) := ComputableInPolyTime.filterWithInput h0 (lt.comp ((ComputableInPolyTime.snd _ _).prod
    ((computable_lineLength.comp sh).comp (.fst _ _))))
  exact ComputableInPolyTime.mapWithInput h1
    (computable_linePoint.comp ((sh.comp (.fst _ _)).prod (.snd _ _)))

attribute [local irreducible] recLine wireRecs midCol blueEdge orVertex order

/-- Encoding of the lists of segments and tiles. -/
abbrev encLists : (List Seg × List (ℕ × ℕ)) × List (ℕ × ℕ) ↪ List Bool :=
  encProd (encProd (encList encSeg) (encList encTile)) (encList encTile)

/-- Encoding of a graph with the order of its edges and a bound. -/
abbrev encGTB : (AndOrGraph × List ℕ) × ℕ ↪ List Bool := encProd encGT encUnary

theorem computable_recs : ComputableInPolyTime
    (fun x : (AndOrGraph × List ℕ) × ℕ => wireRecs x.1.1 x.1.2) encGTB (encList encRec) :=
  computable_wireRecs.comp (.fst _ _)

theorem computable_line : ComputableInPolyTime
    (fun x : ((AndOrGraph × List ℕ) × ℕ) × WireRec => recLine x.1.2 x.2) (encProd encGTB encRec)
      (encList encTile) :=
  computable_recLine.comp (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))

theorem computable_wordLists : ComputableInPolyTime
    (fun x : (AndOrGraph × List ℕ) × ℕ => wordLists x.1.1 x.1.2 x.2) encGTB encLists := by
  have s1 : ComputableInPolyTime (fun x : List (ℕ × ℕ) × Bool => x.1.consecutivePairs.map fun p => (p, x.2))
      (encProd (encList encTile) encBool) (encList encSeg) := by polytime
  have s2 : ComputableInPolyTime (fun l : List (ℕ × ℕ) => l.tail.dropLast) (encList encTile)
      (encList encTile) := by polytime
  have b : ComputableInPolyTime (fun x : ((AndOrGraph × List ℕ) × ℕ) × WireRec => x.2.2)
      (encProd encGTB encRec) encBool := (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have a1 : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => (wireRecs x.1.1 x.1.2).flatMap fun r =>
      (recLine x.2 r).consecutivePairs.map fun p => (p, r.2)) encGTB (encList encSeg) :=
    ComputableInPolyTime.flatMapWithInput computable_recs (s1.comp (computable_line.prod b))
  have a2 : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => (wireRecs x.1.1 x.1.2).flatMap fun r =>
      (recLine x.2 r).tail.dropLast) encGTB (encList encTile) :=
    ComputableInPolyTime.flatMapWithInput computable_recs (s2.comp computable_line)
  have a3 : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => (wireRecs x.1.1 x.1.2).flatMap
      (recLine x.2)) encGTB (encList encTile) := ComputableInPolyTime.flatMapWithInput computable_recs computable_line
  have g : ComputableInPolyTime (fun x : ((AndOrGraph × List ℕ) × ℕ) × ℕ => x.1.1.1) (encProd encGTB encNat)
      encAndOrGraph := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have gt : ComputableInPolyTime (fun x : ((AndOrGraph × List ℕ) × ℕ) × ℕ => x.1.1) (encProd encGTB encNat)
      encGT := (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have n : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => List.range x.1.1.vertices.length)
      encGTB (encList encNat) := by
    have hv : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ => x.1.1.vertices) encGTB
        (encList (encVertex encNat)) := by polytime
    exact ComputableInPolyTime.range_binary.comp ((ComputableInPolyTime.length_list _).comp hv)
  have f : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ =>
      (List.range x.1.1.vertices.length).filter (orVertex x.1.1)) encGTB (encList encNat) :=
    ComputableInPolyTime.filterWithInput n (computable_orVertex.comp (g.prod (.snd _ _)))
  have dbl : ComputableInPolyTime (fun x : ℕ × ℕ => (x.1, 2 * x.2)) (encProd encNat encNat) encTile := by
    polytime
  have a4 : ComputableInPolyTime (fun x : (AndOrGraph × List ℕ) × ℕ =>
      ((List.range x.1.1.vertices.length).filter (orVertex x.1.1)).map fun t => (midCol x.1.1 x.1.2 t, 2 * t))
      encGTB (encList encTile) := ComputableInPolyTime.mapWithInput f
    (dbl.comp ((computable_midCol.comp (gt.prod (.snd _ _))).prod (.snd _ _)))
  exact (a1.prod ((ComputableInPolyTime.listAppend encTile).comp (a4.prod a2))).prod a3

theorem computable_openings : ComputableInPolyTime
    (fun x : ((AndOrGraph × List ℕ) × ℕ) × List Bool => openings x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encGTB (encList encBool)) (encList (encProd encTile encTile)) := by
  have z := (ComputableInPolyTime.zip encRec encBool).comp
    ((computable_recs.comp (.fst encGTB (encList encBool))).prod (.snd _ _))
  have s : ComputableInPolyTime (fun x : List (ℕ × ℕ) × Bool =>
      x.1.consecutivePairs.map fun p => if x.2 then (p.2, p.1) else p)
      (encProd (encList encTile) encBool) (encList (encProd encTile encTile)) := by polytime
  have p1 : ComputableInPolyTime (fun x : (((AndOrGraph × List ℕ) × ℕ) × List Bool) × (WireRec × Bool) =>
      (x.1.1, x.2.1)) (encProd (encProd encGTB (encList encBool)) (encProd encRec encBool))
      (encProd encGTB encRec) :=
    ((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  exact ComputableInPolyTime.flatMapWithInput z (s.comp ((computable_line.comp p1).prod
    ((ComputableInPolyTime.snd _ _).comp (.snd _ _))))

/-! ### Doors and placements -/

/-- Encoding of pairs of neighbouring tiles. -/
abbrev encOpen : List ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool := encList (encProd encTile encTile)

theorem computable_openSides : ComputableInPolyTime
    (fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => openSides x.1 x.2) (encProd encOpen encTile) encFour := by
  have h (s : Side) : ComputableInPolyTime (fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      x.1.any (opensTest x.2 s)) (encProd encOpen encTile) encBool := by
    cases s <;> unfold opensTest nextTest <;> polytime
  exact (h .left).prod ((h .right).prod ((h .bottom).prod (h .top)))

/-- Segments, tiles with a door that opens outwards, and openings. -/
abbrev encENO : (List Seg × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
  encProd (encProd (encList encSeg) (encList encTile)) encOpen

theorem computable_tileState : ComputableInPolyTime
    (fun x : ((List Seg × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
      tileState x.1.1.1 x.1.1.2 x.1.2 x.2) (encProd encENO encTile) (encProd encKey encFour) := by
  have k := computable_tileKey.comp
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst encENO encTile)).prod (.snd _ _))
  have o := computable_openSides.comp
    (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst encENO encTile)).prod (.snd _ _))
  have m : ComputableInPolyTime (fun x : Key × Four => x.1.mask x.2.get) (encProd encKey encFour) encFour :=
    .of_finite _
  exact k.prod (m.comp (k.prod o))

/-- The resting states of a tile as a table. -/
def restTable (x : Key × Four) : List (Ax × Orientation) :=
  let t := tileData x.1
  ((owned motionFrame x.1.ports x.2.get t.inner).zip
    ((t.rest.find? fun e : Four × List ℕ => decide (e.1 = x.2)).elim [] (·.2))).map fun e => (e.1, ori e.2)

theorem motionRest_eq (k : Key) (S : Four) (d : Ax) :
    motionRest k S d = ((restTable (k, S)).find? fun e : Ax × Orientation => decide (e.1 = d)).elim default Prod.snd := by
  unfold motionRest restTable
  simp only [List.find?_map]
  change _ = Option.elim (Option.map _ (List.find? (fun e : Ax × ℕ => decide (e.1 = d)) _)) _ _
  cases List.find? (fun e : Ax × ℕ => decide (e.1 = d)) _ <;> rfl

theorem computable_motionRest : ComputableInPolyTime
    (fun x : (Key × Four) × Ax => motionRest x.1.1 x.1.2 x.2) (encProd (encProd encKey encFour) encAx)
      encOrientation := by
  have t : ComputableInPolyTime restTable (encProd encKey encFour)
      (encList (encProd encAx encOrientation)) := .of_finite _
  have f : ComputableInPolyTime (fun x : List (Ax × Orientation) × Ax =>
      (x.1.find? fun e : Ax × Orientation => decide (e.1 = x.2)).elim default (Prod.snd : Ax × Orientation → Orientation))
      (encProd (encList (encProd encAx encOrientation)) encAx) encOrientation := by polytime
  have e : (fun x : (Key × Four) × Ax => motionRest x.1.1 x.1.2 x.2) = _ :=
    funext fun x => motionRest_eq x.1.1 x.1.2 x.2
  rw [e]
  exact f.comp ((t.comp (.fst _ _)).prod (.snd _ _))

end Doors.Tiles
