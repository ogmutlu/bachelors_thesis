import Doors.Hypotheses
import Doors.Tiles.MotionPolyTime

/-!
# Checking a visibility drawing in polynomial time
-/

namespace Doors

open Cslib.Complexity Turing.MultiTapeTM

namespace DrawnGraph

/-- The list has no duplicates. -/
def nodupTest (l : List ℕ) : Bool := decide (l.dedup.length = l.length)

/-- Two numbered bars at the same height are disjoint. -/
def barTest (b c : Bar × ℕ) : Bool :=
  decide (b.2 = c.2) || (decide (b.1.height ≠ c.1.height) ||
    (decide (b.1.right < c.1.left) || decide (c.1.right < b.1.left)))

/-- The column `x` lies above the bar. -/
def inBar (x : ℕ) (b : Bar) : Bool := decide (b.left ≤ x) && decide (x ≤ b.right)

/-- A third bar does not block an edge. -/
def freeTest (x : ℕ) (b c d : Bar) : Bool :=
  !inBar x d || ((decide (d.height < b.height) && decide (d.height < c.height)) ||
    (decide (b.height < d.height) && decide (c.height < d.height)))

/-- The test for one edge with its column. -/
def edgeTest (g : DrawnGraph) (e : (ℕ × ℕ) × ℕ) : Bool :=
  (decide (e.1.1 ∈ g.graph.vertices) && (decide (e.1.2 ∈ g.graph.vertices) && decide (e.1.1 ≠ e.1.2))) &&
  ((inBar e.2 (g.bar e.1.1) && (inBar e.2 (g.bar e.1.2) &&
    decide ((g.bar e.1.1).height ≠ (g.bar e.1.2).height))) &&
    g.graph.vertices.all fun v => decide (v = e.1.1) || (decide (v = e.1.2) ||
      freeTest e.2 (g.bar e.1.1) (g.bar e.1.2) (g.bar v)))

/-- The test for a visibility drawing. -/
def test (g : DrawnGraph) : Bool :=
  (nodupTest g.graph.vertices && (decide (g.bars.length = g.graph.vertices.length) &&
    decide (g.columns.length = g.graph.edges.length))) &&
  ((nodupTest g.columns && (g.bars.all fun b => decide (b.left ≤ b.right))) &&
    ((g.bars.zipIdx.all fun b => g.bars.zipIdx.all fun c => barTest b c) &&
      (g.graph.edges.zip g.columns).all fun e => edgeTest g e))

theorem nodupTest_iff {l : List ℕ} : nodupTest l = true ↔ l.Nodup := by
  rw [nodupTest, decide_eq_true_eq]
  exact ⟨fun h => List.dedup_eq_self.1 ((List.dedup_sublist l).eq_of_length h), fun h => by rw [h.dedup]⟩

theorem inBar_iff {x : ℕ} {b : Bar} : inBar x b = true ↔ b.left ≤ x ∧ x ≤ b.right := by simp [inBar]

theorem edgeTest_iff {g : DrawnGraph} {e : (ℕ × ℕ) × ℕ} : edgeTest g e = true ↔
    (e.1.1 ∈ g.graph.vertices ∧ e.1.2 ∈ g.graph.vertices ∧ e.1.1 ≠ e.1.2) ∧
    ((g.bar e.1.1).left ≤ e.2 ∧ e.2 ≤ (g.bar e.1.1).right) ∧ ((g.bar e.1.2).left ≤ e.2 ∧ e.2 ≤ (g.bar e.1.2).right) ∧
      (g.bar e.1.1).height ≠ (g.bar e.1.2).height ∧ ∀ v ∈ g.graph.vertices, v ≠ e.1.1 → v ≠ e.1.2 →
        (g.bar v).left ≤ e.2 → e.2 ≤ (g.bar v).right → (g.bar v).height < min (g.bar e.1.1).height (g.bar e.1.2).height ∨
          max (g.bar e.1.1).height (g.bar e.1.2).height < (g.bar v).height := by
  simp only [edgeTest, Bool.and_eq_true, decide_eq_true_eq, inBar_iff, List.all_eq_true, Bool.or_eq_true, freeTest,
    Bool.not_eq_true', lt_min_iff, max_lt_iff, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun v _ => ?_))))))))
  constructor
  · rintro (h | h | h | h) h1 h2 h3 h4
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd (inBar_iff.2 ⟨h3, h4⟩) (by simp [h])
    · exact h
  · intro h
    by_cases h1 : v = e.1.1
    · exact .inl h1
    · by_cases h2 : v = e.1.2
      · exact .inr (.inl h2)
      · by_cases h3 : inBar e.2 (g.bar v) = true
        · obtain ⟨h3, h4⟩ := inBar_iff.1 h3
          exact .inr (.inr (.inr (h h1 h2 h3 h4)))
        · exact .inr (.inr (.inl (by simpa using h3)))

theorem test_iff {g : DrawnGraph} : g.test = true ↔ g.IsVisibilityDrawing := by
  simp only [test, Bool.and_eq_true, nodupTest_iff, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩
    have key (i : ℕ) (h : i < g.graph.edges.length) := edgeTest_iff.1 (h7 (g.graph.edges[i], g.columns.getD i 0) (by
      rw [List.getD_eq_getElem _ _ (h3 ▸ h)]
      have hz : i < (g.graph.edges.zip g.columns).length := by simp [h3, h]
      have := List.getElem_mem hz
      rwa [List.getElem_zip] at this))
    refine ⟨h1, h2, h3, fun e he => ?_, h5, ?_, h4, fun i h => (key i h).2⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact (key i hi).1
    · refine List.pairwise_iff_getElem.2 fun i j hi hj hij he => ?_
      have := h6 (g.bars[i], i) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi)) (g.bars[j], j)
        (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj))
      simp only [barTest, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this with h | h | h
      · omega
      · exact absurd he h
      · exact h
  · intro h
    refine ⟨⟨h.vertices_nodup, h.bars_length, h.columns_length⟩, ⟨h.columns_nodup, h.bars_valid⟩, ?_, ?_⟩
    · rintro ⟨b, i⟩ hb ⟨c, j⟩ hc
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hb)
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hc)
      simp only [barTest, Bool.or_eq_true, decide_eq_true_eq]
      have p := List.pairwise_iff_getElem.1 h.bars_disjoint
      rcases lt_trichotomy i j with hij | rfl | hij
      · by_cases he : g.bars[i].height = g.bars[j].height
        · exact .inr (.inr (p i j hi hj hij he))
        · exact .inr (.inl he)
      · exact .inl rfl
      · by_cases he : g.bars[i].height = g.bars[j].height
        · exact .inr (.inr (p j i hj hi hij he.symm).symm)
        · exact .inr (.inl he)
    · intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hi' : i < g.graph.edges.length := by rw [List.length_zip] at hi; omega
      have hc : i < g.columns.length := by rw [List.length_zip] at hi; omega
      rw [List.getElem_zip]
      have := h.edges_visible i hi'
      simp only [List.getD_eq_getElem _ _ hc] at this
      exact edgeTest_iff.2 ⟨h.edges_valid _ (List.getElem_mem hi'), this⟩

/-! ### Running time -/

theorem computable_nodupTest : ComputableInPolyTime nodupTest (encList encNat) encBool := by
  unfold nodupTest; polytime

theorem computable_bar : ComputableInPolyTime (fun x : DrawnGraph × ℕ => x.1.bar x.2)
    (encProd encDrawnGraph encNat) encBar := by
  have h : ComputableInPolyTime (fun x : (List Bar × List ℕ) × ℕ => x.1.1.getD (x.1.2.idxOf x.2) default)
      (encProd (encProd (encList encBar) (encList encNat)) encNat) encBar := by polytime
  have v : ComputableInPolyTime (fun g : DrawnGraph => g.graph.vertices) encDrawnGraph (encList encNat) := by
    polytime
  have b : ComputableInPolyTime (fun g : DrawnGraph => g.bars) encDrawnGraph (encList encBar) := by polytime
  exact h.comp (((b.prod v).comp (.fst _ _)).prod (.snd _ _))

theorem computable_inBar : ComputableInPolyTime (fun x : ℕ × Bar => inBar x.1 x.2) (encProd encNat encBar)
    encBool := by unfold inBar; polytime

theorem computable_freeTest : ComputableInPolyTime (fun x : ((ℕ × Bar) × Bar) × Bar => freeTest x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encProd (encProd (encProd encNat encBar) encBar) encBar) encBool := by
  have h1 : ComputableInPolyTime (fun x : ((ℕ × Bar) × Bar) × Bar => (x.1.1.1, x.2))
    (encProd (encProd (encProd encNat encBar) encBar) encBar) (encProd encNat encBar) := by polytime
  have h2 : ComputableInPolyTime (fun x : ((ℕ × Bar) × Bar) × Bar =>
      ((decide (x.2.height < x.1.1.2.height) && decide (x.2.height < x.1.2.height)) ||
        (decide (x.1.1.2.height < x.2.height) && decide (x.1.2.height < x.2.height))))
    (encProd (encProd (encProd encNat encBar) encBar) encBar) encBool := by polytime
  have o : ComputableInPolyTime (fun x : Bool × Bool => !x.1 || x.2) (encProd encBool encBool) encBool := .of_finite _
  exact o.comp ((computable_inBar.comp h1).prod h2)

theorem computable_vertices : ComputableInPolyTime (fun g : DrawnGraph => g.graph.vertices) encDrawnGraph
    (encList encNat) := by polytime

theorem computable_edgeTest : ComputableInPolyTime (fun x : DrawnGraph × ((ℕ × ℕ) × ℕ) => edgeTest x.1 x.2)
    (encProd encDrawnGraph (encProd (encProd encNat encNat) encNat)) encBool := by
  have g := ComputableInPolyTime.fst encDrawnGraph (encProd (encProd encNat encNat) encNat)
  have e := ComputableInPolyTime.snd encDrawnGraph (encProd (encProd encNat encNat) encNat)
  have vs := computable_vertices.comp g
  have e1 : ComputableInPolyTime (fun x : DrawnGraph × ((ℕ × ℕ) × ℕ) => x.2.1.1) _ encNat :=
    ((ComputableInPolyTime.fst _ _).comp (.fst _ _)).comp e
  have e2 : ComputableInPolyTime (fun x : DrawnGraph × ((ℕ × ℕ) × ℕ) => x.2.1.2) _ encNat :=
    ((ComputableInPolyTime.snd _ _).comp (.fst _ _)).comp e
  have c : ComputableInPolyTime (fun x : DrawnGraph × ((ℕ × ℕ) × ℕ) => x.2.2) _ encNat :=
    (ComputableInPolyTime.snd _ _).comp e
  have b1 := computable_bar.comp (g.prod e1)
  have b2 := computable_bar.comp (g.prod e2)
  have mem : ComputableInPolyTime (fun x : ℕ × List ℕ => decide (x.1 ∈ x.2)) (encProd encNat (encList encNat))
      encBool := by polytime
  have ne : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 ≠ x.2)) (encProd encNat encNat) encBool := by polytime
  have eq : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 = x.2)) (encProd encNat encNat) encBool := by polytime
  have hh : ComputableInPolyTime (fun x : Bar × Bar => decide (x.1.height ≠ x.2.height)) (encProd encBar encBar)
      encBool := by polytime
  have and : ComputableInPolyTime (fun x : Bool × Bool => x.1 && x.2) (encProd encBool encBool) encBool := .of_finite _
  have or : ComputableInPolyTime (fun x : Bool × Bool => x.1 || x.2) (encProd encBool encBool) encBool := .of_finite _
  have t1 := and.comp ((mem.comp (e1.prod vs)).prod (and.comp ((mem.comp (e2.prod vs)).prod (ne.comp (e1.prod e2)))))
  have t2 := and.comp ((computable_inBar.comp (c.prod b1)).prod (and.comp ((computable_inBar.comp (c.prod b2)).prod
    (hh.comp (b1.prod b2)))))
  have x := ComputableInPolyTime.fst (encProd encDrawnGraph (encProd (encProd encNat encNat) encNat)) encNat
  have v := ComputableInPolyTime.snd (encProd encDrawnGraph (encProd (encProd encNat encNat) encNat)) encNat
  have t3 := ComputableInPolyTime.allWith (test := fun y : (DrawnGraph × ((ℕ × ℕ) × ℕ)) × ℕ =>
      decide (y.2 = y.1.2.1.1) || (decide (y.2 = y.1.2.1.2) ||
        freeTest y.1.2.2 (y.1.1.bar y.1.2.1.1) (y.1.1.bar y.1.2.1.2) (y.1.1.bar y.2))) (par := fun x => x)
      (or.comp ((eq.comp (v.prod (e1.comp x))).prod (or.comp ((eq.comp (v.prod (e2.comp x))).prod
        (computable_freeTest.comp ((((c.comp x).prod (b1.comp x)).prod (b2.comp x)).prod
          (computable_bar.comp ((g.comp x).prod v)))))))) .id' vs
  exact and.comp (t1.prod (and.comp (t2.prod t3)))

theorem computable_barTest : ComputableInPolyTime (fun x : (Bar × ℕ) × (Bar × ℕ) => barTest x.1 x.2)
    (encProd (encProd encBar encUnary) (encProd encBar encUnary)) encBool := by
  unfold barTest; polytime

/-- **The check runs in polynomial time.** -/
theorem computable_test : ComputableInPolyTime test encDrawnGraph encBool := by
  have and : ComputableInPolyTime (fun x : Bool × Bool => x.1 && x.2) (encProd encBool encBool) encBool := .of_finite _
  have vs := computable_vertices
  have es : ComputableInPolyTime (fun g : DrawnGraph => g.graph.edges) encDrawnGraph (encList (encProd encNat encNat)) := by
    polytime
  have bs : ComputableInPolyTime (fun g : DrawnGraph => g.bars) encDrawnGraph (encList encBar) := by polytime
  have cs : ComputableInPolyTime (fun g : DrawnGraph => g.columns) encDrawnGraph (encList encNat) := by polytime
  have eq : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 = x.2)) (encProd encNat encNat) encBool := by polytime
  have l1 := eq.comp (((ComputableInPolyTime.unary_to_binary.comp (.length_list encBar)).comp bs).prod
    ((ComputableInPolyTime.unary_to_binary.comp (.length_list encNat)).comp vs))
  have l2 := eq.comp (((ComputableInPolyTime.unary_to_binary.comp (.length_list encNat)).comp cs).prod
    ((ComputableInPolyTime.unary_to_binary.comp (.length_list (encProd encNat encNat))).comp es))
  have t1 := and.comp ((computable_nodupTest.comp vs).prod (and.comp (l1.prod l2)))
  have bv : ComputableInPolyTime (fun l : List Bar => l.all fun b => decide (b.left ≤ b.right)) (encList encBar)
      encBool := by polytime
  have t2 := and.comp ((computable_nodupTest.comp cs).prod (bv.comp bs))
  have zs := (ComputableInPolyTime.zipIdx encBar).comp bs
  have t3 := ComputableInPolyTime.allWith (test := fun x : DrawnGraph × (Bar × ℕ) =>
      x.1.bars.zipIdx.all fun c => barTest x.2 c) (par := fun x => x)
    (ComputableInPolyTime.allWith (test := fun y : (Bar × ℕ) × (Bar × ℕ) => barTest y.1 y.2)
      (par := fun x : DrawnGraph × (Bar × ℕ) => x.2) computable_barTest (.snd _ _) (zs.comp (.fst _ _))) .id' zs
  have ez := (ComputableInPolyTime.zip (encProd encNat encNat) encNat).comp (es.prod cs)
  have t4 := ComputableInPolyTime.allWith (test := fun x : DrawnGraph × ((ℕ × ℕ) × ℕ) => edgeTest x.1 x.2)
    (par := fun x => x) computable_edgeTest .id' ez
  exact and.comp (t1.prod (and.comp (t2.prod (and.comp (t3.prod t4)))))

end DrawnGraph

end Doors
