import Doors.Coloring.Grid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Planar 3-Coloring is NP-hard

The reduction from 3-Coloring to 3-Coloring of graphs with a visibility drawing.
-/

namespace Doors.Coloring

open Cslib.Complexity Turing.MultiTapeTM

/-- The edge joins two different declared vertices. -/
def good (V : List ℕ) (e : ℕ × ℕ) : Bool := !decide (e.1 = e.2) && (decide (e.1 ∈ V) && decide (e.2 ∈ V))

/-- The rows of the two ends, the lower one first. -/
def ends (V : List ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  if V.idxOf e.1 < V.idxOf e.2 then (V.idxOf e.1, V.idxOf e.2) else (V.idxOf e.2, V.idxOf e.1)

/-- One vertical wire for each edge. -/
def wires (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) := (G.edges.filter (good G.vertices)).map (ends G.vertices)

/-- The tile in column `e` and row `w`. -/
def kind (W : List (ℕ × ℕ)) (e w : ℕ) : TK :=
  if w = (W.getD e (0, 0)).1 then .first else if w = (W.getD e (0, 0)).2 then .last else .cross

/-- The drawn graph of the reduction. -/
def toDrawn (G : Cslib.Complexity.Graph) : DrawnGraph :=
  gridGraph G.vertices.length (wires G).length (kind (wires G))

/-! ### Correctness -/

theorem mem_wires {G : Cslib.Complexity.Graph} {p : ℕ × ℕ} : p ∈ wires G ↔ ∃ u ∈ G.vertices, ∃ v ∈ G.vertices,
    ((u, v) ∈ G.edges ∨ (v, u) ∈ G.edges) ∧ G.vertices.idxOf u < G.vertices.idxOf v ∧
      p = (G.vertices.idxOf u, G.vertices.idxOf v) := by
  simp only [wires, List.mem_map, List.mem_filter, good, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨he, hne, hu, hv⟩, rfl⟩
    simp only at hne hu hv
    have : G.vertices.idxOf u ≠ G.vertices.idxOf v := fun h => hne ((List.idxOf_inj hu).1 h)
    by_cases h : G.vertices.idxOf u < G.vertices.idxOf v
    · exact ⟨u, hu, v, hv, .inl he, h, by simp only [ends, ite_eq_left h]⟩
    · exact ⟨v, hv, u, hu, .inr he, by omega, by simp only [ends, ite_eq_right h]⟩
  · rintro ⟨u, hu, v, hv, he, h, rfl⟩
    have hne : u ≠ v := by rintro rfl; exact absurd h (lt_irrefl _)
    rcases he with he | he
    · exact ⟨(u, v), ⟨he, hne, hu, hv⟩, by simp only [ends, ite_eq_left h]⟩
    · exact ⟨(v, u), ⟨he, hne.symm, hv, hu⟩, by simp only [ends, ite_eq_right (not_lt.2 h.le)]⟩

/-- The grid can be colored iff the rows can be colored so that the ends of every wire differ. -/
theorem grid_iff {n : ℕ} {W : List (ℕ × ℕ)} (hW : ∀ p ∈ W, p.1 < p.2 ∧ p.2 < n) :
    (gridGraph n W.length (kind W)).graph ∈ ThreeColoring ↔
      ∃ h : ℕ → ℕ, (∀ w ≤ n, h w < 3) ∧ ∀ p ∈ W, h p.1 ≠ h p.2 := by
  rw [gridGraph_iff]
  constructor
  · rintro ⟨h, b, h1, -, h3⟩
    refine ⟨h, h1, fun p hp => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.1 hp
    obtain ⟨hlt, hn⟩ := hW _ hp
    have hk : ∀ w, kind W e w = if w = W[e].1 then .first else if w = W[e].2 then .last else .cross := by
      intro w; rw [kind, List.getD_eq_getElem _ _ he]
    have up : ∀ w, W[e].1 < w → w ≤ W[e].2 → b e w = h W[e].1 := by
      intro w
      induction w with
      | zero => omega
      | succ w ih =>
        intro a1 a2
        have r := h3 e he w (by omega)
        rw [hk] at r
        by_cases hw : w = W[e].1
        · rw [ite_eq_left hw] at r
          simp only [TK.rel, Bool.and_eq_true, decide_eq_true_eq, true_and] at r
          rw [r, hw]
        · rw [ite_eq_right hw, ite_eq_right (by omega)] at r
          simp only [TK.rel, Bool.and_eq_true, decide_eq_true_eq, true_and] at r
          rw [← r]; exact ih (by omega) (by omega)
    have r := h3 e he _ hn
    rw [hk, ite_eq_right (by omega), ite_eq_left rfl] at r
    simp only [TK.rel, Bool.and_eq_true, decide_eq_true_eq, true_and] at r
    rwa [up _ hlt le_rfl] at r
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, fun e w => if e < W.length ∧ (W.getD e (0, 0)).1 < w then h (W.getD e (0, 0)).1 else 0, h1, ?_, ?_⟩
    · intro e _ w _
      simp only
      split
      · rename_i hc
        rw [List.getD_eq_getElem _ _ hc.1]
        have := hW _ (List.getElem_mem hc.1)
        exact h1 _ (by omega)
      · omega
    · intro e he w hw
      have hp := List.getElem_mem he
      obtain ⟨hlt, hn⟩ := hW _ hp
      have hd := h2 _ hp
      simp only [kind, List.getD_eq_getElem _ _ he, he, true_and]
      by_cases c1 : w = W[e].1
      · rw [ite_eq_left c1, ite_eq_left (by omega : W[e].1 < w + 1), c1]
        simp [TK.rel]
      · by_cases c2 : w = W[e].2
        · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_left (by omega : W[e].1 < w), c2]
          simpa [TK.rel] using hd
        · rw [ite_eq_right c1, ite_eq_right c2]
          by_cases c3 : W[e].1 < w
          · rw [ite_eq_left c3, ite_eq_left (by omega : W[e].1 < w + 1)]; simp [TK.rel]
          · rw [ite_eq_right c3, ite_eq_right (by omega : ¬ W[e].1 < w + 1)]; simp [TK.rel]

theorem toDrawn_iff (G : Cslib.Complexity.Graph) : G ∈ ThreeColoring ↔ toDrawn G ∈ DrawnPlanarThreeColoring := by
  have hW : ∀ p ∈ wires G, p.1 < p.2 ∧ p.2 < G.vertices.length := by
    intro p hp
    obtain ⟨u, hu, v, hv, -, h, rfl⟩ := mem_wires.1 hp
    exact ⟨h, List.idxOf_lt_length_iff.2 hv⟩
  have key : toDrawn G ∈ DrawnPlanarThreeColoring ↔ (gridGraph G.vertices.length (wires G).length (kind (wires G))).graph ∈
      ThreeColoring := ⟨fun h => h.2, fun h => ⟨gridGraph_isVisibilityDrawing, h⟩⟩
  rw [key, grid_iff hW, mem_KColoring_iff]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine ⟨fun w => if w < G.vertices.length then c (G.vertices.getD w 0) else 0, fun w _ => ?_, fun p hp => ?_⟩
    · simp only
      split
      · rename_i hw
        rw [List.getD_eq_getElem _ _ hw]; exact h1 _ (List.getElem_mem hw)
      · omega
    · obtain ⟨u, hu, v, hv, he, h, rfl⟩ := mem_wires.1 hp
      have lu := List.idxOf_lt_length_iff.2 hu
      have lv := List.idxOf_lt_length_iff.2 hv
      simp only [lu, lv, ↓reduceIte, List.getD_eq_getElem _ _ lu, List.getD_eq_getElem _ _ lv, List.getElem_idxOf]
      exact h2 u hu v hv (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨by rintro rfl; exact absurd h (lt_irrefl _), he⟩)
  · rintro ⟨h, h1, h2⟩
    refine ⟨fun v => h (G.vertices.idxOf v), fun v hv => h1 _ (List.idxOf_lt_length_iff.2 hv).le, fun u hu v hv hadj => ?_⟩
    obtain ⟨hne, he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 hadj
    have : G.vertices.idxOf u ≠ G.vertices.idxOf v := fun h => hne ((List.idxOf_inj hu).1 h)
    rcases lt_or_gt_of_ne this with hlt | hlt
    · exact h2 _ (mem_wires.2 ⟨u, hu, v, hv, he, hlt, rfl⟩)
    · exact (h2 _ (mem_wires.2 ⟨v, hv, u, hu, he.symm, hlt, rfl⟩)).symm

/-! ### Running time -/

/-- Encoding of the tiles. -/
noncomputable def encTK : TK ↪ List Bool := ((Fintype.equivFin TK).toEmbedding.trans Fin.valEmbedding).trans encNat

/-- Encoding of a pair of numbers. -/
abbrev enc2 : ℕ × ℕ ↪ List Bool := encProd encNat encNat

/-- Encoding of the vertices with the wires. -/
abbrev encVW : List ℕ × List (ℕ × ℕ) ↪ List Bool := encProd (encList encNat) (encList enc2)

/-- Encoding of a bar or of an edge of a tile. -/
abbrev enc3 : ℕ × ℕ × ℕ ↪ List Bool := encProd encNat enc2

theorem computable_wires : ComputableInPolyTime wires encGraph (encList enc2) := by
  have v : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices) encGraph (encList encNat) := by polytime
  have e : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.edges) encGraph (encList enc2) := by polytime
  have i : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.idxOf x.2) (encProd (encList encNat) encNat) encNat := by
    have : ComputableInPolyTime (fun x : List ℕ × ℕ => x.1.idxOf x.2) (encProd (encList encNat) encNat) encUnary := by
      polytime
    exact ComputableInPolyTime.unary_to_binary.comp this
  have p1 : ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => (x.1, x.2.1)) (encProd (encList encNat) enc2)
      (encProd (encList encNat) encNat) := (ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have p2 : ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => (x.1, x.2.2)) (encProd (encList encNat) enc2)
      (encProd (encList encNat) encNat) := (ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have m : ComputableInPolyTime (fun x : List ℕ × ℕ => decide (x.2 ∈ x.1)) (encProd (encList encNat) encNat) encBool :=
    .decide_mem (.fst _ _) (.snd _ _)
  have ne : ComputableInPolyTime (fun x : ℕ × ℕ => !decide (x.1 = x.2)) enc2 encBool := by polytime
  have and : ComputableInPolyTime (fun x : Bool × Bool => x.1 && x.2) (encProd encBool encBool) encBool := .of_finite _
  have g : ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => good x.1 x.2) (encProd (encList encNat) enc2) encBool :=
    and.comp ((ne.comp (.snd _ _)).prod (and.comp ((m.comp p1).prod (m.comp p2))))
  have lt : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 < x.2)) enc2 encBool := by polytime
  have t : ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => ends x.1 x.2) (encProd (encList encNat) enc2) enc2 := by
    have r := (lt.comp ((i.comp p1).prod (i.comp p2))).ite ((i.comp p1).prod (i.comp p2)) ((i.comp p2).prod (i.comp p1))
    refine (congrArg (fun f => ComputableInPolyTime f (encProd (encList encNat) enc2) enc2) (funext fun x => ?_)).mpr r
    simp only [ends, Function.comp_apply, decide_eq_true_eq]
  have f : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.edges.filter (good G.vertices)) encGraph (encList enc2) :=
    ComputableInPolyTime.filterWithInput e (g.comp ((v.comp (.fst _ _)).prod (.snd _ _)))
  exact ComputableInPolyTime.mapWithInput f (t.comp ((v.comp (.fst _ _)).prod (.snd _ _)))

theorem computable_kind : ComputableInPolyTime (fun x : List (ℕ × ℕ) × (ℕ × ℕ) => kind x.1 x.2.1 x.2.2)
    (encProd (encList enc2) enc2) encTK := by
  have g : ComputableInPolyTime (fun x : List (ℕ × ℕ) × ℕ => x.1.getD x.2 (0, 0)) (encProd (encList enc2) encNat) enc2 := by
    polytime
  have q : ComputableInPolyTime (fun x : List (ℕ × ℕ) × (ℕ × ℕ) => (x.1.getD x.2.1 (0, 0), x.2.2))
      (encProd (encList enc2) enc2) (encProd enc2 encNat) :=
    (g.comp ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))).prod
      ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have c1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => decide (x.2 = x.1.1)) (encProd enc2 encNat) encBool := by polytime
  have c2 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => decide (x.2 = x.1.2)) (encProd enc2 encNat) encBool := by polytime
  have r := (c1.comp q).ite (.const (encOut := encTK) TK.first) ((c2.comp q).ite (.const TK.last) (.const TK.cross))
  refine (congrArg (fun f => ComputableInPolyTime f (encProd (encList enc2) enc2) encTK) (funext fun x => ?_)).mpr r
  simp only [kind, Function.comp_apply, decide_eq_true_eq]

theorem computable_len : ComputableInPolyTime (fun x : List ℕ × List (ℕ × ℕ) => x.1.length) encVW encNat :=
  (ComputableInPolyTime.unary_to_binary.comp (.length_list encNat)).comp (.fst _ _)

theorem computable_vertices' : ComputableInPolyTime (fun x : List ℕ × List (ℕ × ℕ) => List.range (count x.1.length x.2.length))
    encVW (encList encNat) := by
  have c : ComputableInPolyTime (fun x : List ℕ × List (ℕ × ℕ) => 11 * ((x.1.length + 1) * (x.2.length + 1))) encVW encUnary := by
    polytime
  exact ComputableInPolyTime.range_binary.comp c

theorem computable_mod11 : ComputableInPolyTime (fun u : ℕ => (⟨u % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11)) encNat
    (Fin.valEmbedding.trans encNat) := by
  have h : ComputableInPolyTime (fun u : ℕ => u % 11) encNat encNat := by polytime
  exact h.of_enc_eq fun _ => rfl

theorem computable_barOf : ComputableInPolyTime (fun x : (List ℕ × List (ℕ × ℕ)) × ℕ => barOf x.1.1.length (kind x.1.2) x.2)
    (encProd encVW encNat) encBar := by
  have q : ComputableInPolyTime (fun x : (List ℕ × List (ℕ × ℕ)) × ℕ => (x.1.1.length, x.2)) (encProd encVW encNat) enc2 :=
    (computable_len.comp (.fst _ _)).prod (.snd _ _)
  have d11 : ComputableInPolyTime (fun x : ℕ × ℕ => (x.2 / 11, x.1 + 1)) enc2 enc2 := by polytime
  have dv : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 / x.2) enc2 encNat := by polytime
  have md : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 % x.2) enc2 encNat := .binary_mod' (.fst _ _) (.snd _ _)
  have ew : ComputableInPolyTime (fun x : (List ℕ × List (ℕ × ℕ)) × ℕ => (x.2 / 11 / (x.1.1.length + 1), x.2 / 11 % (x.1.1.length + 1)))
      (encProd encVW encNat) enc2 := (dv.comp (d11.comp q)).prod (md.comp (d11.comp q))
  have k := computable_kind.comp (((ComputableInPolyTime.snd (encList encNat) (encList enc2)).comp (.fst _ encNat)).prod ew)
  have tab : ComputableInPolyTime (fun x : TK × Fin 11 => x.1.bar (nameOf x.2)) (encProd encTK (Fin.valEmbedding.trans encNat))
      enc3 := .of_finite _
  have t := tab.comp (k.prod (computable_mod11.comp (.snd _ _)))
  have l : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ) => (26 * x.1.2.1 + x.2.1) * (x.1.1 + 1))
      (encProd (encProd encNat enc2) enc3) encNat := by polytime
  have r : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ) => (26 * x.1.2.1 + x.2.2.1) * (x.1.1 + 1) + x.1.1)
      (encProd (encProd encNat enc2) enc3) encNat := by polytime
  have h : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ) => 9 * x.1.2.2 + x.2.2.2)
      (encProd (encProd encNat enc2) enc3) encNat := by polytime
  have a := ((computable_len.comp (ComputableInPolyTime.fst encVW encNat)).prod ew).prod t
  exact encBar_mk_polyTime (l.comp a) (r.comp a) (h.comp a)

/-- `glob` as a case distinction. -/
theorem glob_eq (n e w v : ℕ) : glob n e w v = if v = 2 then 11 * ((n + 1) * (e + 1) + w) else
    if v = 3 then 11 * ((n + 1) * e + (w + 1)) + 1 else 11 * ((n + 1) * e + w) + if v < 2 then v else v - 2 := by
  rcases v with _ | _ | _ | _ | v <;> simp [glob, num]

theorem computable_glob : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => glob x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encProd (encProd encNat enc2) encNat) encNat := by
  have c1 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => decide (x.2 = 2)) (encProd (encProd encNat enc2) encNat)
      encBool := by polytime
  have c2 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => decide (x.2 = 3)) (encProd (encProd encNat enc2) encNat)
      encBool := by polytime
  have a1 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => 11 * ((x.1.1 + 1) * (x.1.2.1 + 1) + x.1.2.2))
      (encProd (encProd encNat enc2) encNat) encNat := by polytime
  have a2 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => 11 * ((x.1.1 + 1) * x.1.2.1 + (x.1.2.2 + 1)) + 1)
      (encProd (encProd encNat enc2) encNat) encNat := by polytime
  have a3 : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => 11 * ((x.1.1 + 1) * x.1.2.1 + x.1.2.2))
      (encProd (encProd encNat enc2) encNat) encNat := by polytime
  have a4 : ComputableInPolyTime (fun v : ℕ => if v < 2 then v else v - 2) encNat encNat := by polytime
  have add : ComputableInPolyTime (fun x : ℕ × ℕ => x.1 + x.2) enc2 encNat := by polytime
  have r := c1.ite a1 (c2.ite a2 (add.comp (a3.prod (a4.comp (.snd _ _)))))
  refine (congrArg (fun f => ComputableInPolyTime f (encProd (encProd encNat enc2) encNat) encNat) (funext fun x => ?_)).mpr r
  simp only [glob_eq, Function.comp_apply, decide_eq_true_eq]

theorem computable_allEdges : ComputableInPolyTime (fun x : List ℕ × List (ℕ × ℕ) => allEdges x.1.length x.2.length (kind x.2))
    encVW (encList (encProd enc2 encNat)) := by
  have rm : ComputableInPolyTime (fun x : List ℕ × List (ℕ × ℕ) => List.range x.2.length) encVW (encList encNat) :=
    ComputableInPolyTime.range_binary.comp ((ComputableInPolyTime.length_list enc2).comp (.snd _ _))
  have rn : ComputableInPolyTime (fun x : List ℕ × List (ℕ × ℕ) => List.range x.1.length) encVW (encList encNat) :=
    ComputableInPolyTime.range_binary.comp ((ComputableInPolyTime.length_list encNat).comp (.fst _ _))
  have ed : ComputableInPolyTime TK.edges encTK (encList enc3) := .of_finite _
  -- the place `(n, (e, w))`
  have ew : ComputableInPolyTime (fun x : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => (x.1.2, x.2)) (encProd (encProd encVW encNat) encNat)
      enc2 := ((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _)
  have vw : ComputableInPolyTime (fun x : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => x.1.1) (encProd (encProd encVW encNat) encNat)
      encVW := (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have pl := (computable_len.comp vw).prod ew
  have k := computable_kind.comp (((ComputableInPolyTime.snd (encList encNat) (encList enc2)).comp vw).prod ew)
  have col : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × ℕ => (26 * x.1.2.1 + x.2) * (x.1.1 + 1) + x.1.2.2)
      (encProd (encProd encNat enc2) encNat) encNat := by polytime
  have f : ComputableInPolyTime (fun x : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ × ℕ) => ((glob x.1.1 x.1.2.1 x.1.2.2 x.2.1,
      glob x.1.1 x.1.2.1 x.1.2.2 x.2.2.1), (26 * x.1.2.1 + x.2.2.2) * (x.1.1 + 1) + x.1.2.2)) (encProd (encProd encNat enc2) enc3)
      (encProd enc2 encNat) :=
    ((computable_glob.comp ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))).prod
      (computable_glob.comp ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))))).prod
      (col.comp ((ComputableInPolyTime.fst _ _).prod ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))))
  have t : ComputableInPolyTime (fun x : ((List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => tileEdges x.1.1.1.length (kind x.1.1.2) x.1.2 x.2)
      (encProd (encProd encVW encNat) encNat) (encList (encProd enc2 encNat)) :=
    ComputableInPolyTime.mapWithInput (ed.comp k) (f.comp ((pl.comp (.fst _ _)).prod (.snd _ _)))
  exact ComputableInPolyTime.flatMapWithInput rm (ComputableInPolyTime.flatMapWithInput (rn.comp (.fst _ _)) t)

theorem computable_toDrawn : ComputableInPolyTime toDrawn encGraph encDrawnGraph := by
  have v : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices) encGraph (encList encNat) := by polytime
  have vw := v.prod computable_wires
  have es : ComputableInPolyTime (fun l : List ((ℕ × ℕ) × ℕ) => l.map Prod.fst) (encList (encProd enc2 encNat)) (encList enc2) :=
    .map (.fst _ _)
  have cs : ComputableInPolyTime (fun l : List ((ℕ × ℕ) × ℕ) => l.map Prod.snd) (encList (encProd enc2 encNat)) (encList encNat) :=
    .map (.snd _ _)
  have bs : ComputableInPolyTime (fun x : List ℕ × List (ℕ × ℕ) => (List.range (count x.1.length x.2.length)).map
      (barOf x.1.length (kind x.2))) encVW (encList encBar) := ComputableInPolyTime.mapWithInput computable_vertices' computable_barOf
  exact encDrawnGraph_mk_polyTime (encGraph_mk_polyTime (computable_vertices'.comp vw) (es.comp (computable_allEdges.comp vw)))
    (bs.comp vw) (cs.comp (computable_allEdges.comp vw))

/-- **Planar 3-Coloring is NP-hard**, also when the drawing is part of the input. -/
theorem drawnPlanarThreeColoring_npHard : NPHard encDrawnGraph DrawnPlanarThreeColoring :=
  ThreeColoring_npHard.trans ⟨toDrawn, computable_toDrawn, toDrawn_iff⟩

end Doors.Coloring
