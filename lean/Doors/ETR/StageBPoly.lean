import Doors.ETR.StageB
import Doors.ETR.StageAPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# The planar half runs in polynomial time
-/

namespace Doors.ETR

open Cslib.Complexity Turing.MultiTapeTM StageB

/-- Encoding of the tiles. -/
noncomputable def encTK : TK ↪ List Bool := ((Fintype.equivFin TK).toEmbedding.trans Fin.valEmbedding).trans encNat

/-- The renamed variables, and how many variables there are. -/
theorem computable_vs : ComputableInPolyTime vs (encList encAtom) (encList encNat) := by
  unfold vs Atom.vars
  exact ComputableInPolyTime.dedup (by polytime)

theorem computable_idxOf : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.idxOf x.2) (encProd (encList encNat) encNat)
    encNat := by
  have : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.idxOf x.2) (encProd (encList encNat) encNat) encUnary := by
    polytime
  exact ComputableInPolyTime.unary_to_binary.comp this

theorem computable_ren : ComputableInPolyTime (fun A : List Atom => A.map (ren (vs A))) (encList encAtom) (encList encAtom) := by
  have i := computable_idxOf
  have v := computable_vs
  have f : ComputableInPolyTime (fun p : List Atom × Atom => ren (vs p.1) p.2) (encProd (encList encAtom) encAtom) encAtom := by
    unfold ren; polytime
  exact ComputableInPolyTime.mapWithInput .id' f

/-! ### The grid -/

/-- Encoding of a constraint of a tile. -/
abbrev encLCon : LCon ↪ List Bool := encProd encAtom (encProd enc3 (encList encNat))

/-- Encoding of a constraint with its tile. -/
abbrev encRec : (ℕ × ℕ) × LCon ↪ List Bool := encProd enc2 encLCon

/-- `glob` as a case distinction. -/
theorem glob_eq (R e w v : ℕ) : glob R e w v = if v = 2 then num R (e + 1) w 0 else
    if v = 3 then num R e (w + 1) 1 else num R e w (if v < 2 then v else v - 2) := by
  rcases v with _ | _ | _ | _ | v <;> simp [glob]

theorem computable_glob : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => glob x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encProd (encProd encNat enc2) encNat) encNat := by
  have c1 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => decide (x.2 = 2)) (encProd (encProd encNat enc2) encNat)
      encBool := by polytime
  have c2 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => decide (x.2 = 3)) (encProd (encProd encNat enc2) encNat)
      encBool := by polytime
  have a1 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => num x.1.1 (x.1.2.1 + 1) x.1.2.2 0)
      (encProd (encProd encNat enc2) encNat) encNat := by unfold num; polytime
  have a2 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => num x.1.1 x.1.2.1 (x.1.2.2 + 1) 1)
      (encProd (encProd encNat enc2) encNat) encNat := by unfold num; polytime
  have a4 : ComputableInPolyTime (fun v : ℕ => if v < 2 then v else v - 2) encNat encNat := by polytime
  have a3 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => num x.1.1 x.1.2.1 x.1.2.2 (if x.2 < 2 then x.2 else x.2 - 2))
      (encProd (encProd encNat enc2) encNat) encNat := by
    have := a4.comp (ComputableInPolyTime.snd (encProd encNat enc2) encNat)
    unfold num; polytime
  have r := c1.ite' a1 (c2.ite' a2 a3)
  refine (congrArg (fun f => ComputableInPolyTime f (encProd (encProd encNat enc2) encNat) encNat) (funext fun x => ?_)).mpr r
  simp only [glob_eq, decide_eq_true_eq]

theorem computable_cons : ComputableInPolyTime TK.cons encTK (encList encLCon) := .of_finite _

section

variable {γ : Type} {eγ : γ ↪ List Bool} {R C : γ → ℕ} {K : γ → ℕ → ℕ → TK}
  (hR : ComputableInPolyTime R eγ encUnary) (hC : ComputableInPolyTime C eγ encUnary)
  (hK : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => K p.1 p.2.1 p.2.2) (encProd eγ enc2) encTK)

include hR hC in
theorem computable_tiles : ComputableInPolyTime (fun x => tiles (R x) (C x)) eγ (encList enc2) := by
  have rc := ComputableInPolyTime.range_binary.comp hC
  have rr : ComputableInPolyTime (fun p : γ × ℕ => List.range (R p.1)) (encProd eγ encNat) (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (hR.comp (.fst _ _))
  have m : ComputableInPolyTime (fun p : γ × ℕ => (List.range (R p.1)).map fun w => (p.2, w)) (encProd eγ encNat)
      (encList enc2) :=
    ComputableInPolyTime.mapWithInput (f := fun (p : γ × ℕ) (w : ℕ) => (p.2, w)) rr
      (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
  exact ComputableInPolyTime.flatMapWithInput (f := fun x e => (List.range (R x)).map fun w => (e, w)) rc m

include hR hC hK in
theorem computable_recs (t : ℕ) : ComputableInPolyTime (fun x => recs (R x) (C x) (K x) t) eγ (encList encRec) := by
  have tl := computable_tiles hR hC
  have test : ComputableInPolyTime (fun c : LCon => decide (c.1.1 = t)) encLCon encBool := by polytime
  have f : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => (K q.1 q.2.1 q.2.2).cons.filter fun c => decide (c.1.1 = t))
      (encProd eγ enc2) (encList encLCon) :=
    (ComputableInPolyTime.filter test).comp (computable_cons.comp hK)
  have m : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) =>
      ((K q.1 q.2.1 q.2.2).cons.filter fun c => decide (c.1.1 = t)).map fun c => (q.2, c)) (encProd eγ enc2)
      (encList encRec) :=
    ComputableInPolyTime.mapWithInput (f := fun (q : γ × (ℕ × ℕ)) (c : LCon) => (q.2, c)) f
      (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _))
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun x p => ((K x p.1 p.2).cons.filter fun c => decide (c.1.1 = t)).map fun c => (p, c)) tl m

include hR hC hK in
theorem computable_allRecs : ComputableInPolyTime (fun x => allRecs (R x) (C x) (K x)) eγ (encList encRec) :=
  ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (computable_recs hR hC hK 0) (computable_recs hR hC hK 1))
    (computable_recs hR hC hK 2)) (computable_recs hR hC hK 3)) (computable_recs hR hC hK 4)

include hR in
/-- The global number of a local name of a constraint. -/
theorem computable_gname (f : Atom → ℕ) (hf : ComputableInPolyTime f encAtom encNat) :
    ComputableInPolyTime (fun p : γ × ((ℕ × ℕ) × LCon) => glob (R p.1) p.2.1.1 p.2.1.2 (f p.2.2.1))
      (encProd eγ encRec) encNat :=
  computable_glob.comp (((ComputableInPolyTime.unary_to_binary.comp (hR.comp (.fst _ _))).prod
    ((ComputableInPolyTime.fst _ _).comp (.snd _ _))).prod
    (hf.comp ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))))

include hR hC hK in
theorem computable_system : ComputableInPolyTime (fun x => system (R x) (C x) (K x)) eγ encETRInv := by
  have g1 := computable_gname hR (fun a => a.2.1) (by polytime)
  have g2 := computable_gname hR (fun a => a.2.2.1) (by polytime)
  have g3 := computable_gname hR (fun a => a.2.2.2) (by polytime)
  have rc := fun t => computable_recs hR hC hK t
  have cnt : ComputableInPolyTime (fun x => count (R x) (C x)) eγ encNat := by
    have := ComputableInPolyTime.unary_to_binary.comp hR
    have := ComputableInPolyTime.unary_to_binary.comp hC
    unfold count; polytime
  refine encETRInv_mk_polyTime cnt ?_ ?_ ?_ ?_ ?_
  · exact ComputableInPolyTime.mapWithInput (f := fun x r => (gatom (R x) r).2.1) (rc 0) g1
  · exact ComputableInPolyTime.mapWithInput (f := fun x r => (((gatom (R x) r).2.1, (gatom (R x) r).2.2.1),
      (gatom (R x) r).2.2.2)) (rc 1) ((g1.prod g2).prod g3)
  · exact ComputableInPolyTime.mapWithInput (f := fun x r => (((gatom (R x) r).2.1, (gatom (R x) r).2.2.1),
      (gatom (R x) r).2.2.2)) (rc 2) ((g1.prod g2).prod g3)
  · exact ComputableInPolyTime.mapWithInput (f := fun x r => ((gatom (R x) r).2.1, (gatom (R x) r).2.2.1)) (rc 3)
      (g1.prod g2)
  · exact ComputableInPolyTime.mapWithInput (f := fun x r => ((gatom (R x) r).2.1, (gatom (R x) r).2.2.1)) (rc 4)
      (g1.prod g2)

include hR in
/-- A local bar placed in a tile. -/
theorem computable_place {f : γ × ℕ → ℕ × ℕ} {g : γ × ℕ → ℕ × ℕ × ℕ}
    (hf : ComputableInPolyTime f (encProd eγ encNat) enc2) (hg : ComputableInPolyTime g (encProd eγ encNat) enc3) :
    ComputableInPolyTime (fun p => place (R p.1) (f p).1 (f p).2 (g p)) (encProd eγ encNat) encBar := by
  have hR' : ComputableInPolyTime (fun p : γ × ℕ => R p.1) (encProd eγ encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hR.comp (.fst _ _))
  have e := (ComputableInPolyTime.fst encNat encNat).comp hf
  have w := (ComputableInPolyTime.snd encNat encNat).comp hf
  have b1 := (ComputableInPolyTime.fst encNat enc2).comp hg
  have b2 := (ComputableInPolyTime.fst encNat encNat).comp ((ComputableInPolyTime.snd encNat enc2).comp hg)
  have b3 := (ComputableInPolyTime.snd encNat encNat).comp ((ComputableInPolyTime.snd encNat enc2).comp hg)
  unfold place
  exact encBar_mk_polyTime (by polytime) (by polytime) (by polytime)

theorem computable_mod10 : ComputableInPolyTime (fun u : ℕ => (⟨u % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10)) encNat
    (Fin.valEmbedding.trans encNat) := by
  have h : ComputableInPolyTime (fun u : ℕ => u % 10) encNat encNat := by polytime
  exact h.of_enc_eq fun _ => rfl

include hR hC hK in
theorem computable_bars : ComputableInPolyTime (fun x => (drawn (R x) (C x) (K x)).bars) eγ (encList encBar) := by
  have cnt : ComputableInPolyTime (fun x => count (R x) (C x)) eγ encUnary := by unfold count; polytime
  have rg := ComputableInPolyTime.range_binary.comp cnt
  have hR' : ComputableInPolyTime (fun p : γ × ℕ => R p.1 + 1) (encProd eγ encNat) encNat := by
    have := ComputableInPolyTime.unary_to_binary.comp (hR.comp (ComputableInPolyTime.fst eγ encNat))
    polytime
  have hC' : ComputableInPolyTime (fun p : γ × ℕ => C p.1) (encProd eγ encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hC.comp (.fst _ _))
  have d10 : ComputableInPolyTime (fun p : γ × ℕ => p.2 / 10) (encProd eγ encNat) encNat := by polytime
  have dv : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 / x.2) enc2 encNat := by polytime
  have md : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 % x.2) enc2 encNat := .binary_mod' (.fst _ _) (.snd _ _)
  have ew : ComputableInPolyTime (fun p : γ × ℕ => (p.2 / 10 / (R p.1 + 1), p.2 / 10 % (R p.1 + 1)))
      (encProd eγ encNat) enc2 := (dv.comp (d10.prod hR')).prod (md.comp (d10.prod hR'))
  have hRb : ComputableInPolyTime (fun p : γ × ℕ => R p.1) (encProd eγ encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hR.comp (.fst _ _))
  have c : ComputableInPolyTime (fun p : γ × ℕ => decide (p.2 / 10 / (R p.1 + 1) < C p.1 ∧ p.2 / 10 % (R p.1 + 1) < R p.1))
      (encProd eγ encNat) encBool := by
    have lt : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 < x.2)) enc2 encBool := by polytime
    have and : ComputableInPolyTime (fun x : Bool × Bool => x.1 && x.2) (encProd encBool encBool) encBool := .of_finite _
    have e := (ComputableInPolyTime.fst encNat encNat).comp ew
    have w := (ComputableInPolyTime.snd encNat encNat).comp ew
    have r := and.comp ((lt.comp (e.prod hC')).prod (lt.comp (w.prod hRb)))
    refine (congrArg (fun f => ComputableInPolyTime f (encProd eγ encNat) encBool) (funext fun p => ?_)).mpr r
    simp only [Function.comp_apply, Bool.decide_and]
  have k : ComputableInPolyTime (fun p : γ × ℕ => kindAt (R p.1) (C p.1) (K p.1) (p.2 / 10 / (R p.1 + 1))
      (p.2 / 10 % (R p.1 + 1))) (encProd eγ encNat) encTK := by
    have r := c.ite' (hK.comp ((ComputableInPolyTime.fst _ _).prod ew)) (.const (encOut := encTK) TK.empty)
    refine (congrArg (fun f => ComputableInPolyTime f (encProd eγ encNat) encTK) (funext fun p => ?_)).mpr r
    simp only [kindAt, decide_eq_true_eq, Function.comp_apply]
  have tab : ComputableInPolyTime (fun x : TK × Fin 10 => x.1.bar (nameOf x.2)) (encProd encTK (Fin.valEmbedding.trans encNat))
      enc3 := .of_finite _
  have t := tab.comp (k.prod (computable_mod10.comp (.snd _ _)))
  have b1 : ComputableInPolyTime (fun p : γ × ℕ => barOf (R p.1) (C p.1) (K p.1) p.2) (encProd eγ encNat) encBar :=
    computable_place hR ew t
  have m1 := ComputableInPolyTime.mapWithInput (f := fun x i => barOf (R x) (C x) (K x) i) rg b1
  have ar := computable_allRecs hR hC hK
  have pl : ComputableInPolyTime (fun q : γ × ((ℕ × ℕ) × LCon) => place (R q.1) q.2.1.1 q.2.1.2 q.2.2.2.1)
      (encProd eγ encRec) encBar := by
    have hR2 : ComputableInPolyTime (fun q : γ × ((ℕ × ℕ) × LCon) => R q.1) (encProd eγ encRec) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hR.comp (.fst _ _))
    have e := (ComputableInPolyTime.fst encNat encNat).comp ((ComputableInPolyTime.fst enc2 encLCon).comp
      (ComputableInPolyTime.snd eγ encRec))
    have w := (ComputableInPolyTime.snd encNat encNat).comp ((ComputableInPolyTime.fst enc2 encLCon).comp
      (ComputableInPolyTime.snd eγ encRec))
    have g : ComputableInPolyTime (fun q : γ × ((ℕ × ℕ) × LCon) => q.2.2.2.1) (encProd eγ encRec) enc3 := by polytime
    have b1 := (ComputableInPolyTime.fst encNat enc2).comp g
    have b2 := (ComputableInPolyTime.fst encNat encNat).comp ((ComputableInPolyTime.snd encNat enc2).comp g)
    have b3 := (ComputableInPolyTime.snd encNat encNat).comp ((ComputableInPolyTime.snd encNat enc2).comp g)
    unfold place
    exact encBar_mk_polyTime (by polytime) (by polytime) (by polytime)
  have m2 := ComputableInPolyTime.mapWithInput (f := fun x r => gbar (R x) r) ar pl
  exact ComputableInPolyTime.listAppend' m1 m2

include hR hC hK in
theorem computable_columns : ComputableInPolyTime (fun x => (drawn (R x) (C x) (K x)).columns) eγ (encList encNat) := by
  have ar := computable_allRecs hR hC hK
  have l : ComputableInPolyTime (fun q : γ × ((ℕ × ℕ) × LCon) => q.2.2.2.2) (encProd eγ encRec) (encList encNat) := by
    polytime
  have b : ComputableInPolyTime (fun s : (γ × ((ℕ × ℕ) × LCon)) × ℕ => (64 * s.1.2.1.1 + s.2) * (R s.1.1 + 1) + s.1.2.1.2)
      (encProd (encProd eγ encRec) encNat) encNat := by
    have := ComputableInPolyTime.unary_to_binary.comp (hR.comp ((ComputableInPolyTime.fst eγ encRec).comp
      (ComputableInPolyTime.fst (encProd eγ encRec) encNat)))
    polytime
  have g := ComputableInPolyTime.mapWithInput (f := fun q x => (64 * q.2.1.1 + x) * (R q.1 + 1) + q.2.1.2) l b
  exact ComputableInPolyTime.flatMapWithInput (f := fun x r => gcols (R x) r) ar g

include hR hC hK in
theorem computable_drawn : ComputableInPolyTime (fun x => drawn (R x) (C x) (K x)) eγ encDrawnETRInv :=
  encDrawnETRInv_mk_polyTime (computable_system hR hC hK) (computable_bars hR hC hK) (computable_columns hR hC hK)

end

/-! ### The planar half -/

/-- The kind of a mid tile. -/
def midOf (k : ℕ) : TK := if k = 0 then .mid0 else if k = 1 then .mid1 else if k = 2 then .mid2 else if k = 3 then .mid3 else .mid4

theorem kindOf_eq (n : ℕ) (A : List Atom) (e w : ℕ) : kindOf n A e w =
    if w < n then (if colVar A e = w then .tap else .cross)
    else if e % 3 = 0 then .turnR else if e % 3 = 2 then .turnL else midOf (atomOf A e).1 := by
  unfold kindOf midOf
  split_ifs <;> try rfl
  all_goals (rcases h : (atomOf A e).1 with _ | _ | _ | _ | k <;> simp_all)

abbrev encNA : (ℕ × List Atom) × (ℕ × ℕ) ↪ List Bool := encProd (encProd encNat (encList encAtom)) enc2

theorem computable_mod3_eq (k : ℕ) : ComputableInPolyTime (fun x : (ℕ × List Atom) × (ℕ × ℕ) => decide (x.2.1 % 3 = k))
    encNA encBool := by
  have m : ComputableInPolyTime (fun u : ℕ => u % 3) encNat encNat := by polytime
  have q : ComputableInPolyTime (fun u : ℕ => decide (u = k)) encNat encBool := by polytime
  exact (q.comp m).comp (by polytime : ComputableInPolyTime (fun x : (ℕ × List Atom) × (ℕ × ℕ) => x.2.1) encNA encNat)

theorem computable_atomOf : ComputableInPolyTime (fun x : (ℕ × List Atom) × (ℕ × ℕ) => atomOf x.1.2 x.2.1) encNA encAtom := by
  unfold atomOf; polytime

theorem computable_colVar : ComputableInPolyTime (fun x : (ℕ × List Atom) × (ℕ × ℕ) => colVar x.1.2 x.2.1) encNA encNat := by
  have a := computable_atomOf
  have c0 := computable_mod3_eq 0
  have c1 := computable_mod3_eq 1
  have r := c0.ite' ((by polytime : ComputableInPolyTime (fun a : Atom => a.2.1) encAtom encNat).comp a)
    (c1.ite' ((by polytime : ComputableInPolyTime (fun a : Atom => a.2.2.1) encAtom encNat).comp a)
      ((by polytime : ComputableInPolyTime (fun a : Atom => a.2.2.2) encAtom encNat).comp a))
  refine (congrArg (fun f => ComputableInPolyTime f encNA encNat) (funext fun x => ?_)).mpr r
  simp only [colVar, decide_eq_true_eq, Function.comp_apply]

theorem computable_midOf : ComputableInPolyTime midOf encNat encTK := by
  have c := fun k : ℕ => (by polytime : ComputableInPolyTime (fun u : ℕ => decide (u = k)) encNat encBool)
  have r := (c 0).ite' (.const (encOut := encTK) TK.mid0) ((c 1).ite' (.const (encOut := encTK) TK.mid1) ((c 2).ite' (.const (encOut := encTK) TK.mid2)
    ((c 3).ite' (.const (encOut := encTK) TK.mid3) (.const (encOut := encTK) TK.mid4))))
  refine (congrArg (fun f => ComputableInPolyTime f encNat encTK) (funext fun x => ?_)).mpr r
  simp only [midOf, decide_eq_true_eq]

theorem computable_kindOf : ComputableInPolyTime (fun x : (ℕ × List Atom) × (ℕ × ℕ) => kindOf x.1.1 x.1.2 x.2.1 x.2.2)
    encNA encTK := by
  have cv := computable_colVar
  have c0 : ComputableInPolyTime (fun x : (ℕ × List Atom) × (ℕ × ℕ) => decide (x.2.2 < x.1.1)) encNA encBool := by polytime
  have c1 : ComputableInPolyTime (fun x : (ℕ × List Atom) × (ℕ × ℕ) => decide (colVar x.1.2 x.2.1 = x.2.2)) encNA encBool := by
    polytime
  have c2 := computable_mod3_eq 0
  have c3 := computable_mod3_eq 2
  have m := computable_midOf.comp ((by polytime : ComputableInPolyTime (fun a : Atom => a.1) encAtom encNat).comp
    computable_atomOf)
  have r := c0.ite' (c1.ite' (.const (encOut := encTK) TK.tap) (.const (encOut := encTK) TK.cross)) (c2.ite' (.const (encOut := encTK) TK.turnR) (c3.ite' (.const (encOut := encTK) TK.turnL) m))
  refine (congrArg (fun f => ComputableInPolyTime f encNA encTK) (funext fun x => ?_)).mpr r
  simp only [kindOf_eq, decide_eq_true_eq, Function.comp_apply]

theorem computable_stageB : ComputableInPolyTime stageB (encList encAtom) encDrawnETRInv := by
  have lv : ComputableInPolyTime (fun A : List Atom => (vs A).length) (encList encAtom) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp computable_vs
  have hR : ComputableInPolyTime (fun A : List Atom => (vs A).length + 1) (encList encAtom) encUnary := by polytime
  have la : ComputableInPolyTime (fun A : List Atom => (A.map (ren (vs A))).length) (encList encAtom) encUnary :=
    (ComputableInPolyTime.length_list encAtom).comp computable_ren
  have hC : ComputableInPolyTime (fun A : List Atom => 3 * (A.map (ren (vs A))).length) (encList encAtom) encUnary := by
    polytime
  have hK : ComputableInPolyTime (fun p : List Atom × (ℕ × ℕ) => kindOf (vs p.1).length (p.1.map (ren (vs p.1))) p.2.1 p.2.2)
      (encProd (encList encAtom) enc2) encTK :=
    computable_kindOf.comp ((((ComputableInPolyTime.unary_to_binary.comp lv).prod computable_ren).comp (.fst _ _)).prod
      (.snd _ _))
  exact computable_drawn hR hC hK
