import Doors.Tiles.MotionPolyTime

/-!
# DoorReplacement and DoorReconfiguration are PSPACE-hard
-/

namespace Doors.Tiles

open Turing.MultiTapeTM Cslib.Complexity Cslib.Complexity.NCL

/-! ### Placements -/

section Rest

/-- Input of `restDoor`. -/
abbrev encENOA := encProd encENO encAx

variable {α : Type} {encIn : α ↪ List Bool}
  {c : α → (List Seg × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))} {p : α → ℕ × ℕ} {d : α → Ax}

theorem computable_restAt (hc : ComputableInPolyTime c encIn encENO) (hp : ComputableInPolyTime p encIn encTile)
    (hd : ComputableInPolyTime d encIn encAx) :
    ComputableInPolyTime (fun x => motionRest (tileState (c x).1.1 (c x).1.2 (c x).2 (p x)).1
      (tileState (c x).1.1 (c x).1.2 (c x).2 (p x)).2 (d x)) encIn encOrientation :=
  computable_motionRest.comp ((computable_tileState.comp (hc.prod hp)).prod hd)

theorem computable_openAt (s : Side) (hc : ComputableInPolyTime c encIn encENO)
    (hp : ComputableInPolyTime p encIn encTile) :
    ComputableInPolyTime (fun x => (openSides (c x).2 (p x)).get s) encIn encBool := by
  have g : ComputableInPolyTime (fun x : Four => x.get s) encFour encBool := .of_finite _
  exact g.comp (computable_openSides.comp (((ComputableInPolyTime.snd _ _).comp hc).prod hp))

end Rest

attribute [local irreducible] motionRest tileState openSides

theorem computable_restDoor : ComputableInPolyTime
    (fun x : ((List Seg × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))) × Ax =>
      restDoor x.1.1.1 x.1.1.2 x.1.2 x.2) encENOA encOrientation := by
  have c : ComputableInPolyTime (fun x : ((List Seg × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))) × Ax => x.1)
      encENOA encENO := .fst _ _
  have a : ComputableInPolyTime (fun x : ((List Seg × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))) × Ax => x.2)
      encENOA encAx := .snd _ _
  have p0 : ComputableInPolyTime (fun d : Ax => (d.x / 24, d.y / 24)) encAx encTile := by polytime
  have p1 : ComputableInPolyTime (fun d : Ax => (d.x / 24 - 1, d.y / 24)) encAx encTile := by polytime
  have p2 : ComputableInPolyTime (fun d : Ax => (d.x / 24, d.y / 24 - 1)) encAx encTile := by polytime
  have t1 : ComputableInPolyTime (fun d : Ax => decide (d.vert = true ∧ d.x % 24 = 0)) encAx encBool := by
    polytime
  have t2 : ComputableInPolyTime (fun d : Ax => decide (d.vert = false ∧ d.y % 24 = 0)) encAx encBool := by
    polytime
  have m : ComputableInPolyTime (fun d : Ax => (⟨d.vert, d.x % 24, d.y % 24⟩ : Ax)) encAx encAx :=
    encAx_mk_polyTime (by polytime) (by polytime) (by polytime)
  have k (e : Ax) : ComputableInPolyTime
      (fun _ : ((List Seg × List (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ))) × Ax => e) encENOA encAx := .const e
  have r := (t1.comp a).ite
    ((computable_openAt .left c (p0.comp a)).ite (computable_restAt c (p0.comp a) (k (motionFrame.port .left)))
      (computable_restAt c (p1.comp a) (k (motionFrame.port .right))))
    ((t2.comp a).ite
      ((computable_openAt .bottom c (p0.comp a)).ite
        (computable_restAt c (p0.comp a) (k (motionFrame.port .bottom)))
        (computable_restAt c (p2.comp a) (k (motionFrame.port .top))))
      (computable_restAt c (p0.comp a) (m.comp a)))
  refine (congrArg (fun f => ComputableInPolyTime f encENOA encOrientation) (funext fun x => ?_)).mpr r
  simp only [restDoor, assemble, Function.comp_apply, decide_eq_true_eq]
  rfl

/-! ### Doors -/

theorem computable_shift' : ComputableInPolyTime (fun x : (ℕ × ℕ) × Ax => motionFrame.shift x.1 x.2)
    (encProd encTile encAx) encAx := by
  have h0 : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + 24 * x.2) (encProd encNat encNat) encNat := by
    polytime
  have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × Ax => x.2) (encProd encTile encAx) encAx := .snd _ _
  have h2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × Ax => x.1) (encProd encTile encAx) encTile := .fst _ _
  exact encAx_mk_polyTime (encAx_vert_polyTime h1)
    (h0.comp ((encAx_x_polyTime h1).prod ((ComputableInPolyTime.fst _ _).comp h2)))
    (h0.comp ((encAx_y_polyTime h1).prod ((ComputableInPolyTime.snd _ _).comp h2)))

theorem computable_doorsOf' : ComputableInPolyTime
    (fun x : (List Seg × List (ℕ × ℕ)) × List (ℕ × ℕ) => doorsOf motionTiles.toTileSet x.1.1 x.1.2 x.2)
      encLists (encList encAx) := by
  refine ComputableInPolyTime.dedup ?_
  have l : ComputableInPolyTime (fun k : Key => (sides.filter k.ports).map motionFrame.port ++ (tileData k).inner)
      encKey (encList encAx) := .of_finite _
  have h : ComputableInPolyTime (fun x : (ℕ × ℕ) × Key => tileDoors motionTiles.toTileSet x.1 x.2)
      (encProd encTile encKey) (encList encAx) :=
    ComputableInPolyTime.mapWithInput (f := fun x : (ℕ × ℕ) × Key => motionFrame.shift x.1)
      (l.comp (.snd _ _)) (computable_shift'.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _)))
  refine ComputableInPolyTime.flatMapWithInput (.snd _ _) ?_
  exact h.comp ((ComputableInPolyTime.snd _ _).prod
    (computable_tileKey.comp (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _))))

theorem computable_toThreshold' : ComputableInPolyTime (Ax.toThreshold 4) encAx encThreshold := by
  unfold Ax.toThreshold; polytime

/-! ### Words -/

attribute [local irreducible] order wordLists openings doorsOf restDoor

theorem computable_gtb : ComputableInPolyTime
    (fun w : Word => ((w.compile, order w), wordBudget w.compile (order w))) encWord encGTB := by
  have g := Word.computableInPolyTime_compile
  have hv : ComputableInPolyTime (fun w : Word => w.compile.vertices) encWord (encList (encVertex encNat)) := by
    polytime
  have n := (ComputableInPolyTime.length_list (encVertex encNat)).comp hv
  have m := (ComputableInPolyTime.length_list encNat).comp computable_order
  have b : ComputableInPolyTime (fun x : ℕ × ℕ => 2 * x.1 + 2 * x.2 + 1) (encProd encUnary encUnary)
      encUnary := by polytime
  exact (g.prod computable_order).prod (b.comp (m.prod n))

theorem computable_lists : ComputableInPolyTime
    (fun w : Word => wordLists w.compile (order w) (wordBudget w.compile (order w))) encWord encLists :=
  computable_wordLists.comp computable_gtb

theorem computable_wordDoors : ComputableInPolyTime wordDoors encWord (encList encAx) :=
  computable_doorsOf'.comp computable_lists

theorem computable_wordPlacement : ComputableInPolyTime (fun x : Word × List Bool => wordPlacement x.1 x.2)
    (encProd encWord (encList encBool)) (encList encOrientation) := by
  have w : ComputableInPolyTime (fun x : Word × List Bool => x.1) (encProd encWord (encList encBool))
      encWord := .fst _ _
  have o := computable_openings.comp ((computable_gtb.comp w).prod (.snd _ _))
  have l := (ComputableInPolyTime.fst _ _).comp (computable_lists.comp w)
  exact ComputableInPolyTime.mapWithInput (computable_wordDoors.comp w)
    (computable_restDoor.comp (((l.prod o).comp (.fst _ _)).prod (.snd _ _)))

theorem computable_thresholds : ComputableInPolyTime
    (fun w : Word => (wordDoors w).map (Ax.toThreshold 4)) encWord (encList encThreshold) :=
  ComputableInPolyTime.mapWithInput computable_wordDoors (computable_toThreshold'.comp (.snd _ _))

/-! ### The door that has to be moved -/

/-- Encoding of a word with the start configuration and an edge. -/
abbrev encWCE : (Word × List Bool) × ℕ ↪ List Bool := encProd (encProd encWord (encList encBool)) encNat

/-- Encoding of sides. -/
def encSide : Side ↪ List Bool :=
  (⟨fun s => match s with
    | .left => (false, false) | .right => (false, true) | .bottom => (true, false) | .top => (true, true), by
    intro s t h; cases s <;> cases t <;> simp_all⟩ : Side ↪ Bool × Bool).trans (encProd encBool encBool)

theorem computable_sideTo : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => sideTo x.1 x.2)
    (encProd encTile encTile) encSide := by
  have h (s : Side) : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℕ) => nextTest x.1 s x.2)
      (encProd encTile encTile) encBool := by
    cases s <;> unfold nextTest <;> polytime
  exact (h .left).ite (.const _) ((h .right).ite (.const _) ((h .bottom).ite (.const _) (.const _)))

theorem computable_targetTiles : ComputableInPolyTime
    (fun x : (Word × List Bool) × ℕ => targetTiles x.1.1 x.1.2 x.2) encWCE (encProd encTile encTile) := by
  have w : ComputableInPolyTime (fun x : (Word × List Bool) × ℕ => x.1.1) encWCE encWord :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have g := computable_gtb.comp w
  have r : ComputableInPolyTime (fun x : List WireRec × ℕ => x.1.getD x.2 ((((0, 0), 0), (0, 0)), false))
      (encProd (encList encRec) encNat) encRec := by polytime
  have l := computable_line.comp (g.prod (r.comp ((computable_recs.comp g).prod (.snd _ _))))
  have b : ComputableInPolyTime (fun x : (Word × List Bool) × ℕ => x.1.2.getD x.2 false) encWCE encBool := by
    polytime
  have l' := b.ite l ((ComputableInPolyTime.listReverse encTile).comp l)
  have e : ComputableInPolyTime (fun l : List (ℕ × ℕ) => (l.getD 1 (0, 0), l.getD 0 (0, 0)))
      (encList encTile) (encProd encTile encTile) := by polytime
  exact e.comp l'

/-! ### The reductions -/

attribute [local irreducible] wordDoors targetTiles sideTo tileKey

theorem computable_reduceReconfiguration :
    ComputableInPolyTime reduceReconfiguration encPlaneWordAndOrNCL encReconfiguration := by
  have w : ComputableInPolyTime (fun x : PlaneWordAndOrNCL.Instance => x.word) encPlaneWordAndOrNCL
      encWord := by polytime
  have i : ComputableInPolyTime (fun x : PlaneWordAndOrNCL.Instance => x.initial) encPlaneWordAndOrNCL
      (encList encBool) := by polytime
  have t : ComputableInPolyTime (fun x : PlaneWordAndOrNCL.Instance => x.target) encPlaneWordAndOrNCL
      (encList encBool) := by polytime
  exact encReconfiguration_mk_polyTime (computable_thresholds.comp w)
    (computable_wordPlacement.comp (w.prod i)) (computable_wordPlacement.comp (w.prod t))

theorem computable_reduceReplacement :
    ComputableInPolyTime reduceReplacement encPlaneWordAndOrNCLEdge encReplacement := by
  have w : ComputableInPolyTime (fun x : PlaneWordAndOrNCLEdge.Instance => x.word) encPlaneWordAndOrNCLEdge
      encWord := by polytime
  have i : ComputableInPolyTime (fun x : PlaneWordAndOrNCLEdge.Instance => x.initial)
      encPlaneWordAndOrNCLEdge (encList encBool) := by polytime
  have e : ComputableInPolyTime (fun x : PlaneWordAndOrNCLEdge.Instance => x.edge)
      encPlaneWordAndOrNCLEdge encNat := by polytime
  have t := computable_targetTiles.comp ((w.prod i).prod e)
  have s := computable_sideTo.comp t
  have l := (ComputableInPolyTime.fst _ _).comp (computable_lists.comp w)
  have p : ComputableInPolyTime motionFrame.port encSide encAx := .of_finite _
  have g : ComputableInPolyTime (fun x : Key × Side => goalOf x.1 x.2) (encProd encKey encSide)
      encOrientation := .of_finite _
  have d := computable_shift'.comp (((ComputableInPolyTime.fst _ _).comp t).prod (p.comp s))
  have k := computable_tileKey.comp (l.prod ((ComputableInPolyTime.fst _ _).comp t))
  exact encReplacement_mk_polyTime (computable_thresholds.comp w)
    (computable_wordPlacement.comp (w.prod i))
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.idxOf encAx).comp ((computable_wordDoors.comp w).prod d)))
    (g.comp (k.prod s))

/-! ### Hardness -/

/-- The hardness part of Corollary 4.16. -/
theorem doorReconfiguration_pspaceHard : PSPACEHard encReconfiguration DoorReconfiguration :=
  PlaneWordAndOrNCL.pspaceHard_of_inv
    (fun x => x.word.ValidPlane ∧ x.initial.length = x.word.compile.edgeCount ∧
      x.target.length = x.word.compile.edgeCount ∧
      x.word.compile.graph.Legal (x.word.compile.config x.initial) ∧
      x.word.compile.graph.Legal (x.word.compile.config x.target))
    PlaneWordAndOrNCL.reduce_spec reduceReconfiguration computable_reduceReconfiguration
    fun _ h => reduceReconfiguration_mem_iff h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- The hardness part of Theorem 4.15. -/
theorem doorReplacement_pspaceHard : PSPACEHard encReplacement DoorReplacement :=
  PlaneWordAndOrNCLEdge.pspaceHard_of_inv
    (fun x => x.word.ValidPlane ∧ x.initial.length = x.word.compile.edgeCount ∧
      x.word.compile.graph.Legal (x.word.compile.config x.initial) ∧ x.edge = 4 ∧
      x.edge < x.word.compile.edgeCount)
    PlaneWordAndOrNCLEdge.reduce_spec reduceReplacement computable_reduceReplacement
    fun _ h => reduceReplacement_mem_iff h.1 h.2.1 h.2.2.1 h.2.2.2.2

/-- The hardness part of Remark 4.17. -/
theorem axisDoorReplacement_pspaceHard : PSPACEHard encReplacement (AxisDoorReplacement 4) :=
  PlaneWordAndOrNCLEdge.pspaceHard_of_inv
    (fun x => x.word.ValidPlane ∧ x.initial.length = x.word.compile.edgeCount ∧
      x.word.compile.graph.Legal (x.word.compile.config x.initial) ∧ x.edge = 4 ∧
      x.edge < x.word.compile.edgeCount)
    PlaneWordAndOrNCLEdge.reduce_spec reduceReplacement computable_reduceReplacement fun x h => by
      have h1 := reduceReplacement_mem_iff h.1 h.2.1 h.2.2.1 h.2.2.2.2
      have h2 := reduceReplacement_axis x
      generalize reduceReplacement x = y at h1 h2
      exact ⟨fun hx => ⟨h1.1 hx, h2⟩, fun hy => h1.2 hy.1⟩

end Doors.Tiles
