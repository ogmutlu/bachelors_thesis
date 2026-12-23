import Doors.Tiles.Drawing
import Doors.Circular.Lemma32
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.UnitRefinement
import CslibFrontier.Computability.Complexity.Problems.SAT.ExactOne.DrawingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums

/-!
# Theorem 3.5: DoorPlacement is NP-hard

The reduction starts from 3-SAT with at most three occurrences per variable, for which the library
computes a planar orthogonal drawing of the incidence graph. The drawing is refined to unit steps and
replaced by tiles of doors.
-/

namespace Doors.Tiles

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.Orthogonal Turing.MultiTapeTM

/-- An upper bound for the length of the wires. -/
def budget (φ : CNF ℕ) : ℕ := 800000 * (φ.numVars + φ.length + φ.vars.length + 1) ^ 2

/-- Refinement of a drawing to unit steps, with a bound for the running time. -/
def refineWithin (b : ℕ) (d : Graph.OrthogonalDrawing) : Graph.OrthogonalDrawing :=
  ⟨d.positions.map (2 • ·), d.routes.map fun r => subdivideWithin b (dilateRoute 2 r)⟩

/-- The doors of a drawing. -/
def drawingDoors (ψ : CNF ℕ) (d : Graph.OrthogonalDrawing) : List Ax :=
  doorsOf placementTiles (segs ψ d) (nands ψ d) (tiles d)

/-- The reduction. -/
def reduce (φ : CNF ℕ) : List Threshold :=
  let x := toDrawnPlanarThreeSATThree φ
  (drawingDoors x.formula (refineWithin (budget φ) x.drawing)).map (Ax.toThreshold 2)

theorem refineWithin_eq {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {b : ℕ}
    (hd : (SAT.incidenceGraph ψ).IsPlanarOrthogonalDrawing d)
    (hb : 2 * Graph.drawingWireLength d ≤ b) : refineWithin b d = d.unitRefinement 2 := by
  unfold refineWithin Graph.OrthogonalDrawing.unitRefinement
  congr 1
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hi' : i < (SAT.incidenceGraph ψ).edges.length := hd.edgeCount ▸ hi
  have ho := hd.orthogonal i hi'
  rw [List.getD_eq_getElem _ _ hi] at ho
  refine subdivideWithin_eq_of_wireLength_le ((isOrthogonal_dilateRoute_iff two_ne_zero _).2 ho) ?_
  rw [wireLength_dilateRoute]
  have : wireLength d.routes[i] ≤ Graph.drawingWireLength d :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.getElem_mem hi))
  omega

theorem unitDrawing {ψ : CNF ℕ} {d : Graph.OrthogonalDrawing} {w h : ℕ}
    (hd : (SAT.incidenceGraph ψ).IsPlanarOrthogonalDrawing d) (hf : Graph.drawingFits d w h) :
    UnitDrawing ψ (d.unitRefinement 2) := by
  have hf' := hd.unitRefinement_fits two_ne_zero hf
  have he : (SAT.incidenceGraph ψ).edges.length = (occurrences ψ).length := by
    simp [SAT.incidenceGraph]
  exact {
    planar := hd.unitRefinement two_ne_zero
    unit := fun i hi e he' => hd.unitRefinement_unit two_ne_zero (he ▸ hi) he'
    long := fun i hi => hd.unitRefinement_length 2 (he ▸ hi)
    pos_positions := fun p hp => ⟨(hf'.1 p hp).1, (hf'.1 p hp).2.2.1⟩
    pos_routes := fun r hr p hp => ⟨(hf'.2 r hr p hp).1, (hf'.2 r hr p hp).2.2.1⟩ }

/-- **The reduction is correct.** -/
theorem reduce_mem_iff (φ : CNF ℕ) : reduce φ ∈ DoorPlacement ↔ φ ∈ ThreeSATThree := by
  have hd := isPlanarOrthogonalDrawing_toDrawnPlanarThreeSATThree φ
  have hc := (toDrawnPlanarThreeSATThree_costs φ).2.2.2.2
  have hb : 2 * Graph.drawingWireLength (toDrawnPlanarThreeSATThree φ).drawing ≤ budget φ := by
    unfold budget; omega
  unfold reduce drawingDoors
  simp only
  rw [refineWithin_eq hd hb, mem_doorPlacement_iff (by decide)
    (show (doorsOf _ _ _ _).Nodup from List.nodup_dedup _)]
  have D := unitDrawing hd (toDrawnPlanarThreeSATThree_fits φ)
  exact (D.exists_legal_iff (width_toPlanarThreeSATThree φ) (count_vars_toPlanarThreeSATThree φ)).trans
    (satisfiable_toPlanarThreeSATThree_iff φ)

theorem reduce_axis (φ : CNF ℕ) : ∀ d ∈ reduce φ, d.IsAxisParallel 2 := by
  intro d hd
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd
  exact e.axis

/-! ### Running time -/

/-- Encoding of doors. -/
enc_structure encAx : Ax where
  vert : encBool, x : encNat, y : encNat

/-- Encoding of tiles. -/
abbrev encTile : ℕ × ℕ ↪ List Bool := encProd encNat encNat

/-- Encoding of segments. -/
abbrev encSeg : Seg ↪ List Bool := encProd (encProd encTile encTile) encBool

/-- Encoding of four values. -/
abbrev encFour : Four ↪ List Bool := encProd encBool (encProd encBool (encProd encBool encBool))

/-- Encoding of the kinds of tiles. -/
abbrev encKey : Key ↪ List Bool := encProd encBool (encProd encFour encFour)

@[fun_prop]
theorem computable_toTile : ComputableInPolyTime toTile Cslib.Orthogonal.encPoint encTile := by
  unfold toTile Cslib.Orthogonal.encPoint; polytime

@[fun_prop]
theorem computable_segTest (s : Side) (b : Bool) :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × Seg => segTest x.1 s b x.2) (encProd encTile encSeg)
      encBool := by
  cases s <;> simp only [segTest, nextTest] <;> polytime

@[fun_prop]
theorem computable_signSides (b : Bool) :
    ComputableInPolyTime (fun x : List Seg × (ℕ × ℕ) => signSides x.1 b x.2)
      (encProd (encList encSeg) encTile) encFour := by
  have h (s : Side) : ComputableInPolyTime (fun x : List Seg × (ℕ × ℕ) => x.1.any (segTest x.2 s b))
      (encProd (encList encSeg) encTile) encBool := by polytime
  exact (h .left).prod ((h .right).prod ((h .bottom).prod (h .top)))

@[fun_prop]
theorem computable_tileKey :
    ComputableInPolyTime (fun x : (List Seg × List (ℕ × ℕ)) × (ℕ × ℕ) => tileKey x.1.1 x.1.2 x.2)
      (encProd (encProd (encList encSeg) (encList encTile)) encTile) encKey := by
  unfold tileKey Four.or; polytime

/-- The doors of a kind of tiles, before shifting. -/
def localDoors (k : Key) : List Ax := (sides.filter k.ports).map frame.port ++ k.inner

@[fun_prop]
theorem computable_localDoors : ComputableInPolyTime localDoors encKey (encList encAx) :=
  .of_finite _

@[fun_prop]
theorem computable_shift :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × Ax => frame.shift x.1 x.2) (encProd encTile encAx) encAx := by
  have h0 : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + 12 * x.2) (encProd encNat encNat) encNat := by
    polytime
  have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × Ax => x.2) (encProd encTile encAx) encAx := .snd _ _
  have h2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × Ax => x.1) (encProd encTile encAx) encTile := .fst _ _
  exact encAx_mk_polyTime (encAx_vert_polyTime h1)
    (h0.comp ((encAx_x_polyTime h1).prod ((ComputableInPolyTime.fst _ _).comp h2)))
    (h0.comp ((encAx_y_polyTime h1).prod ((ComputableInPolyTime.snd _ _).comp h2)))

@[fun_prop]
theorem computable_doorsOf :
    ComputableInPolyTime (fun x : (List Seg × List (ℕ × ℕ)) × List (ℕ × ℕ) => doorsOf placementTiles x.1.1 x.1.2 x.2)
      (encProd (encProd (encList encSeg) (encList encTile)) (encList encTile)) (encList encAx) := by
  refine ComputableInPolyTime.dedup ?_
  have h : ComputableInPolyTime (fun x : (ℕ × ℕ) × Key => tileDoors placementTiles x.1 x.2) (encProd encTile encKey)
      (encList encAx) := by
    change ComputableInPolyTime (fun x : (ℕ × ℕ) × Key => (localDoors x.2).map (frame.shift x.1)) _ _
    polytime
  refine ComputableInPolyTime.flatMapWithInput (.snd _ _) ?_
  exact h.comp ((ComputableInPolyTime.snd _ _).prod
    (computable_tileKey.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))))

@[fun_prop]
theorem computable_toThreshold : ComputableInPolyTime (Ax.toThreshold 2) encAx encThreshold := by
  unfold Ax.toThreshold; polytime

/-! ### The lists computed from a drawing -/

open Graph in
theorem computable_segs :
    ComputableInPolyTime (fun x : CNF ℕ × Graph.OrthogonalDrawing => segs x.1 x.2)
      (encProd encCNF encOrthogonalDrawing) (encList encSeg) := by
  have h1 : ComputableInPolyTime (fun x : CNF ℕ × Graph.OrthogonalDrawing =>
      x.2.routes.zip (occurrences x.1)) (encProd encCNF encOrthogonalDrawing)
      (encList (encProd encRoute SAT.encOccurrence)) := by
    exact (ComputableInPolyTime.zip encRoute SAT.encOccurrence).comp
      ((by polytime : ComputableInPolyTime (fun x : CNF ℕ × Graph.OrthogonalDrawing => x.2.routes)
        (encProd encCNF encOrthogonalDrawing) (encList encRoute)).prod
        (SAT.computableInPolyTime_occurrences.comp (.fst _ _)))
  have h2 : ComputableInPolyTime (fun x : Route × Occurrence ℕ =>
      (x.1.map toTile).consecutivePairs.map fun e => (e, x.2.lit.2))
      (encProd encRoute SAT.encOccurrence) (encList encSeg) := by
    unfold encRoute; polytime
  exact ComputableInPolyTime.flatMapWithInput h1 (h2.comp (.snd _ _))

open Graph in
theorem computable_nands :
    ComputableInPolyTime (fun x : CNF ℕ × Graph.OrthogonalDrawing => nands x.1 x.2)
      (encProd encCNF encOrthogonalDrawing) (encList encTile) := by
  have h1 : ComputableInPolyTime (fun x : CNF ℕ × Graph.OrthogonalDrawing =>
      (x.2.positions.drop x.1.distinctVars.length).map toTile) (encProd encCNF encOrthogonalDrawing)
      (encList encTile) := by
    unfold encCNF; polytime
  have h2 : ComputableInPolyTime (fun r : Route => (r.map toTile).tail.dropLast) encRoute
      (encList encTile) := by
    unfold encRoute; polytime
  have h3 : ComputableInPolyTime (fun x : CNF ℕ × Graph.OrthogonalDrawing =>
      x.2.routes.flatMap fun r => (r.map toTile).tail.dropLast) (encProd encCNF encOrthogonalDrawing)
      (encList encTile) :=
    ComputableInPolyTime.flatMapWithInput (by polytime) (h2.comp (.snd _ _))
  exact (ComputableInPolyTime.listAppend encTile).comp (h1.prod h3)

open Graph in
theorem computable_tiles :
    ComputableInPolyTime tiles encOrthogonalDrawing (encList encTile) := by
  have h1 : ComputableInPolyTime (fun d : Graph.OrthogonalDrawing => d.positions.map toTile)
      encOrthogonalDrawing (encList encTile) := by
    polytime
  have h2 : ComputableInPolyTime (fun r : Route => r.map toTile) encRoute (encList encTile) := by
    unfold encRoute; polytime
  have h3 : ComputableInPolyTime (fun d : Graph.OrthogonalDrawing =>
      d.routes.flatMap fun r => r.map toTile) encOrthogonalDrawing (encList encTile) :=
    ComputableInPolyTime.flatMapWithInput (by polytime) (h2.comp (.snd _ _))
  exact (ComputableInPolyTime.listAppend encTile).comp (h1.prod h3)

attribute [local irreducible] doorsOf segs nands tiles

open Graph in
theorem computable_drawingDoors :
    ComputableInPolyTime (fun x : CNF ℕ × Graph.OrthogonalDrawing => drawingDoors x.1 x.2)
      (encProd encCNF encOrthogonalDrawing) (encList encAx) := by
  have h3 : ComputableInPolyTime (fun x : CNF ℕ × Graph.OrthogonalDrawing => tiles x.2)
      (encProd encCNF encOrthogonalDrawing) (encList encTile) :=
    computable_tiles.comp (ComputableInPolyTime.snd encCNF encOrthogonalDrawing)
  have h := computable_doorsOf.comp ((computable_segs.prod computable_nands).prod h3)
  unfold drawingDoors
  exact h

theorem computable_budget : ComputableInPolyTime budget encCNF encUnary := by
  unfold budget encCNF; polytime

theorem computable_double : ComputableInPolyTime (fun p : Point => 2 • p) Cslib.Orthogonal.encPoint
    Cslib.Orthogonal.encPoint := by
  change ComputableInPolyTime (fun p : Point => ((2 : ℤ) * p.1, (2 : ℤ) * p.2)) _ _
  unfold Cslib.Orthogonal.encPoint
  polytime

open Graph in
theorem computable_refineWithin :
    ComputableInPolyTime (fun x : ℕ × Graph.OrthogonalDrawing => refineWithin x.1 x.2)
      (encProd encUnary encOrthogonalDrawing) encOrthogonalDrawing := by
  have h0 : ComputableInPolyTime (dilateRoute 2) encRoute encRoute :=
    ComputableInPolyTime.mapWithInput .id' (computable_double.comp (.snd _ _))
  have h1 : ComputableInPolyTime (fun x : ℕ × Graph.OrthogonalDrawing => x.2.positions.map (2 • ·))
      (encProd encUnary encOrthogonalDrawing) encRoute :=
    ComputableInPolyTime.mapWithInput (by polytime) (computable_double.comp (.snd _ _))
  have h2 : ComputableInPolyTime (fun x : ℕ × Graph.OrthogonalDrawing =>
      x.2.routes.map fun r => subdivideWithin x.1 (dilateRoute 2 r))
      (encProd encUnary encOrthogonalDrawing) (encList encRoute) :=
    ComputableInPolyTime.mapWithInput (by polytime) (computableInPolyTime_subdivideWithin.comp
      (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (h0.comp (.snd _ _))))
  exact encOrthogonalDrawing_mk_polyTime h1 h2

theorem computable_reduce : ComputableInPolyTime reduce encCNF (encList encThreshold) := by
  have hx := computableInPolyTime_toDrawnPlanarThreeSATThree
  have hf := encDrawnPlanarThreeSATThree_formula_polyTime hx
  have hd := encDrawnPlanarThreeSATThree_drawing_polyTime hx
  exact ComputableInPolyTime.mapWithInput (computable_drawingDoors.comp
    (hf.prod (computable_refineWithin.comp (computable_budget.prod hd))))
    (computable_toThreshold.comp (.snd _ _))

/-! ### Theorem 3.5 and Remark 3.6 -/

theorem reduce_mem_axis_iff (φ : CNF ℕ) : reduce φ ∈ AxisDoorPlacement 2 ↔ φ ∈ ThreeSATThree := by
  have h := reduce_mem_iff φ
  have h' := reduce_axis φ
  generalize reduce φ = D at h h' ⊢
  exact ⟨fun hD => h.1 hD.1, fun hφ => ⟨h.2 hφ, h'⟩⟩

/-- **Theorem 3.5.** -/
theorem doorPlacement_npComplete' : NPComplete (encList encThreshold) DoorPlacement :=
  ⟨doorPlacement_mem_NP', ThreeSATThree_npHard.trans
    ⟨reduce, computable_reduce, fun φ => (reduce_mem_iff φ).symm⟩⟩

/-- **Remark 3.6.** -/
theorem axisDoorPlacement_npComplete' :
    NPComplete (encList encThreshold) (AxisDoorPlacement 2) :=
  ⟨axisDoorPlacement_mem_NP 2, ThreeSATThree_npHard.trans ⟨reduce, computable_reduce, fun φ =>
    (reduce_mem_axis_iff φ).symm⟩⟩

end Doors.Tiles
