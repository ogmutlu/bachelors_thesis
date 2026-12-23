import Doors.Real.Lemma64

/-!
# RealTriangularDoorPlacement is in `∃ℝ`: conclusion
-/

namespace Doors.Real

open Cslib.Complexity Turing.MultiTapeTM

/-- The number of a triangle in the list of all triangles. -/
def itemIndex (I : Instance) : Fin I.shiftable.length ⊕ Fin I.rotatable.length → ℕ
  | .inl i => i
  | .inr j => I.shiftable.length + j

/-- The triangle. -/
def itemAt (I : Instance) : Fin I.shiftable.length ⊕ Fin I.rotatable.length → Item
  | .inl i => shiftItem (I.shiftable.get i)
  | .inr j => rotItem (I.rotatable.get j)

theorem itemsOf_index (I : Instance) (x) : (itemsOf I)[itemIndex I x]? = some (itemAt I x) := by
  rcases x with i | j
  · rw [itemsOf, itemIndex, itemAt, List.getElem?_append_left (by simp), List.getElem?_map]
    simp
  · rw [itemsOf, itemIndex, itemAt, List.getElem?_append_right (by simp), List.getElem?_map]
    simp

theorem exists_itemIndex (I : Instance) {i : ℕ} {t : Item} (h : (itemsOf I)[i]? = some t) :
    ∃ x, itemIndex I x = i ∧ itemAt I x = t := by
  have hi : i < I.shiftable.length + I.rotatable.length := by
    have := (List.getElem?_eq_some_iff.1 h).1
    simpa [itemsOf] using this
  by_cases hi' : i < I.shiftable.length
  · refine ⟨.inl ⟨i, hi'⟩, rfl, ?_⟩
    have := itemsOf_index I (.inl ⟨i, hi'⟩)
    exact Option.some.inj (this.symm.trans h)
  · have e : itemIndex I (.inr ⟨i - I.shiftable.length, by omega⟩) = i := by simp only [itemIndex]; omega
    have := itemsOf_index I (.inr ⟨i - I.shiftable.length, by omega⟩)
    rw [e] at this
    exact ⟨_, e, Option.some.inj (this.symm.trans h)⟩

theorem itemIndex_injective (I : Instance) : Function.Injective (itemIndex I) := by
  rintro (i | i) (j | j) h <;> simp only [itemIndex] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

/-- An instance is solvable if and only if its triangles can be separated by lines. -/
theorem realPlacement_iff {I : Instance} (hI : I.Valid) :
    I ∈ RealTriangularDoorPlacement ↔ systemOf (itemsOf I).length (itemsOf I).zipIdx ∈ PolySystem := by
  rw [systemOf_iff]
  -- the areas of all triangles
  have area (v : Fin I.shiftable.length → Plane) (θ : Fin I.rotatable.length → ℝ) (U W : ℕ → ℝ)
      (h1 : ∀ i, U (itemIndex I (.inl i)) = (v i).1 ∧ W (itemIndex I (.inl i)) = (v i).2)
      (h2 : ∀ j, U (itemIndex I (.inr j)) = Real.cos (θ j) ∧ W (itemIndex I (.inr j)) = Real.sin (θ j)) (x) :
      I.arrangement v θ x = tri ((itemAt I x).corners (U (itemIndex I x)) (W (itemIndex I x))) ∧
        RightIsosceles ((itemAt I x).corners (U (itemIndex I x)) (W (itemIndex I x))) := by
    rcases x with i | j
    · rw [(h1 i).1, (h1 i).2]
      exact ⟨shifted_eq _ _, shiftItem_rightIsosceles (hI.1 _ (List.get_mem _ _)) _ _⟩
    · rw [(h2 j).1, (h2 j).2]
      exact ⟨rotated_eq _ _, rotItem_rightIsosceles (hI.2 _ (List.get_mem _ _)) (Real.cos_sq_add_sin_sq _)⟩
  constructor
  · rintro ⟨-, v, θ, hv, hd⟩
    let U : ℕ → ℝ := fun k => if h : k < I.shiftable.length then (v ⟨k, h⟩).1 else
      if h : k - I.shiftable.length < I.rotatable.length then Real.cos (θ ⟨_, h⟩) else 0
    let W : ℕ → ℝ := fun k => if h : k < I.shiftable.length then (v ⟨k, h⟩).2 else
      if h : k - I.shiftable.length < I.rotatable.length then Real.sin (θ ⟨_, h⟩) else 0
    have h1 (i) : U (itemIndex I (.inl i)) = (v i).1 ∧ W (itemIndex I (.inl i)) = (v i).2 := by
      simp [U, W, itemIndex]
    have h2 (j) : U (itemIndex I (.inr j)) = Real.cos (θ j) ∧ W (itemIndex I (.inr j)) = Real.sin (θ j) := by
      simp [U, W, itemIndex]
    refine ⟨U, W, fun i t hi => ?_, fun i j t t' hij hi hj => ?_⟩
    · obtain ⟨x, rfl, rfl⟩ := exists_itemIndex I hi
      rcases x with i | j
      · rw [(h1 i).1, (h1 i).2]
        simp only [Item.Allowed, itemAt, shiftItem, ite_true]
        exact ⟨⟨(hv i).1, (hv i).2.1⟩, (hv i).2.2⟩
      · rw [(h2 j).1, (h2 j).2]
        simp only [Item.Allowed, itemAt, rotItem, Bool.false_eq_true, ite_false]
        exact Real.cos_sq_add_sin_sq _
    · obtain ⟨x, rfl, rfl⟩ := exists_itemIndex I hi
      obtain ⟨y, rfl, rfl⟩ := exists_itemIndex I hj
      have hxy : x ≠ y := fun e => by rw [e] at hij; exact lt_irrefl _ hij
      have := hd hxy
      obtain ⟨e1, r1⟩ := area v θ U W h1 h2 x
      obtain ⟨e2, r2⟩ := area v θ U W h1 h2 y
      simp only [e1, e2] at this
      exact (disjoint_interior_iff r1 r2).1 this
  · rintro ⟨U, W, ha, hs⟩
    have hθ (j : Fin I.rotatable.length) : ∃ θ : ℝ, U (itemIndex I (.inr j)) = Real.cos θ ∧
        W (itemIndex I (.inr j)) = Real.sin θ := by
      have h := ha _ _ (itemsOf_index I (.inr j))
      simp only [Item.Allowed, itemAt, rotItem, Bool.false_eq_true, ite_false] at h
      set u := U (itemIndex I (.inr j))
      set w := W (itemIndex I (.inr j))
      have hn : ‖(⟨u, w⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [h]
      have h0 : (⟨u, w⟩ : ℂ) ≠ 0 := fun e => by rw [e, norm_zero] at hn; exact zero_ne_one hn
      refine ⟨Complex.arg ⟨u, w⟩, ?_, ?_⟩
      · rw [Complex.cos_arg h0, hn, div_one]
      · rw [Complex.sin_arg, hn, div_one]
    choose θ hθ using hθ
    let v : Fin I.shiftable.length → Plane := fun i => (U (itemIndex I (.inl i)), W (itemIndex I (.inl i)))
    have area := area v θ U W (fun i => ⟨rfl, rfl⟩) hθ
    refine ⟨hI, v, θ, fun i => ?_, fun x y hxy => ?_⟩
    · have h := ha _ _ (itemsOf_index I (.inl i))
      simp only [Item.Allowed, itemAt, shiftItem, ite_true] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    · obtain ⟨e1, r1⟩ := area x
      obtain ⟨e2, r2⟩ := area y
      simp only [e1, e2]
      refine (disjoint_interior_iff r1 r2).2 ?_
      rcases lt_or_gt_of_ne fun e => hxy (itemIndex_injective I e) with h | h
      · exact hs _ _ _ _ h (itemsOf_index I x) (itemsOf_index I y)
      · exact Separated.symm (hs _ _ _ _ h (itemsOf_index I y) (itemsOf_index I x))

/-! ### Running time -/

/-- Encoding of a triangle with two unknowns. -/
abbrev encForm : Form ↪ List Bool := encProd (encProd encIntBin encIntBin) encIntBin

/-- Encoding of a corner. -/
abbrev encCorner : Corner ↪ List Bool := encProd encForm encForm

/-- Encoding of a triangle. -/
abbrev encItem : Item ↪ List Bool :=
  encProd (encProd encCorner (encProd encCorner encCorner)) (encProd encBool (encProd encNat encNat))

theorem computable_shiftItem : ComputableInPolyTime shiftItem (encProd encTriangle encPoint) encItem := by
  have h : ComputableInPolyTime shiftCorner encIntPoint encCorner := by unfold shiftCorner; polytime
  have a : ComputableInPolyTime (fun t : Triangle × (ℕ × ℕ) => t.1.apex) (encProd encTriangle encPoint)
      encIntPoint := by polytime
  have p : ComputableInPolyTime (fun t : Triangle × (ℕ × ℕ) => t.1.p) (encProd encTriangle encPoint)
      encIntPoint := by polytime
  have q : ComputableInPolyTime (fun t : Triangle × (ℕ × ℕ) => t.1.q) (encProd encTriangle encPoint)
      encIntPoint := by polytime
  exact ((h.comp a).prod ((h.comp p).prod (h.comp q))).prod ((ComputableInPolyTime.const true).prod (.snd _ _))

theorem computable_rotItem : ComputableInPolyTime rotItem encTriangle encItem := by
  have h : ComputableInPolyTime (fun x : (ℤ × ℤ) × (ℤ × ℤ) => rotCorner x.1 x.2)
      (encProd encIntPoint encIntPoint) encCorner := by unfold rotCorner; polytime
  have a : ComputableInPolyTime (fun t : Triangle => t.apex) encTriangle encIntPoint := by polytime
  have p : ComputableInPolyTime (fun t : Triangle => t.p) encTriangle encIntPoint := by polytime
  have q : ComputableInPolyTime (fun t : Triangle => t.q) encTriangle encIntPoint := by polytime
  have m : ComputableInPolyTime (fun t : Triangle => (t.p.1 + t.q.1, t.p.2 + t.q.2)) encTriangle
      encIntPoint := by polytime
  exact ((h.comp (m.prod a)).prod ((h.comp (m.prod p)).prod (h.comp (m.prod q)))).prod (.const (false, (0, 0)))

theorem computable_itemsOf : ComputableInPolyTime itemsOf encInstance (encList encItem) := by
  have s : ComputableInPolyTime (fun I : Instance => I.shiftable) encInstance
      (encList (encProd encTriangle encPoint)) := by polytime
  have r : ComputableInPolyTime (fun I : Instance => I.rotatable) encInstance (encList encTriangle) := by
    polytime
  exact (ComputableInPolyTime.listAppend encItem).comp
    ((ComputableInPolyTime.mapWithInput s (computable_shiftItem.comp (.snd _ _))).prod
      (ComputableInPolyTime.mapWithInput r (computable_rotItem.comp (.snd _ _))))

/-- Encoding of monomials. -/
abbrev encMono : ℤ × List ℕ ↪ List Bool := encProd encIntBin (encList encUnary)

theorem computable_itemPolys : ComputableInPolyTime (fun x : Item × ℕ => itemPolys x.1 x.2)
    (encProd encItem encUnary) (encList encPoly) := by
  have i0 : ComputableInPolyTime (fun i : ℕ => 2 * i) encUnary encUnary := by polytime
  have i1 : ComputableInPolyTime (fun i : ℕ => 2 * i + 1) encUnary encUnary := by polytime
  have z : ComputableInPolyTime (fun n : ℕ => (n : ℤ)) encNat encIntBin := by polytime
  have a : ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℤ × ℤ) => ([[(1, [x.1.1])], [(x.2.1, []), (-1, [x.1.1])],
      [(1, [x.1.2])], [(x.2.2, []), (-1, [x.1.2])]] : List Poly))
      (encProd (encProd encUnary encUnary) (encProd encIntBin encIntBin)) (encList encPoly) := by polytime
  have b : ComputableInPolyTime (fun x : ℕ × ℕ => ([[(1, [x.1, x.1]), (1, [x.2, x.2]), (-1, [])],
      [(-1, [x.1, x.1]), (-1, [x.2, x.2]), (1, [])]] : List Poly)) (encProd encUnary encUnary)
      (encList encPoly) := by polytime
  have c : ComputableInPolyTime (fun x : Item × ℕ => x.1.2.1) (encProd encItem encUnary) encBool := by
    polytime
  have s1 : ComputableInPolyTime (fun x : Item × ℕ => x.1.2.2.1) (encProd encItem encUnary) encNat := by
    polytime
  have s2 : ComputableInPolyTime (fun x : Item × ℕ => x.1.2.2.2) (encProd encItem encUnary) encNat := by
    polytime
  have n : ComputableInPolyTime (fun x : Item × ℕ => (2 * x.2, 2 * x.2 + 1)) (encProd encItem encUnary)
      (encProd encUnary encUnary) := (i0.comp (.snd _ _)).prod (i1.comp (.snd _ _))
  exact c.ite (a.comp (n.prod ((z.comp s1).prod (z.comp s2)))) (b.comp n)

theorem computable_sidePoly (s : ℤ) : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × Corner => sidePoly s x.1.1 x.1.2 x.2) (encProd (encProd encUnary encUnary) encCorner)
      encPoly := by
  have f : ComputableInPolyTime (fun x : (ℕ × ℕ) × Form => formPoly s x.1.1 x.2 x.1.2)
      (encProd (encProd encUnary encUnary) encForm) encPoly := by
    have k : ComputableInPolyTime (fun f : Form => (s * f.1.1, s * f.1.2, s * f.2)) encForm
        (encProd encIntBin (encProd encIntBin encIntBin)) := by polytime
    have j : ComputableInPolyTime (fun x : ℕ × ℕ => (x.1, 2 * x.2, 2 * x.2 + 1)) (encProd encUnary encUnary)
        (encProd encUnary (encProd encUnary encUnary)) := by polytime
    have g : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × (ℤ × ℤ × ℤ) =>
        ([(x.2.1, [x.1.1]), (x.2.2.1, [x.1.1, x.1.2.1]), (x.2.2.2, [x.1.1, x.1.2.2])] : Poly))
        (encProd (encProd encUnary (encProd encUnary encUnary)) (encProd encIntBin (encProd encIntBin encIntBin)))
        encPoly := by polytime
    exact g.comp ((j.comp (.fst _ _)).prod (k.comp (.snd _ _)))
  have a : ComputableInPolyTime (fun x : (ℕ × ℕ) × Corner => x.1) (encProd (encProd encUnary encUnary) encCorner)
      (encProd encUnary encUnary) := .fst _ _
  have a1 : ComputableInPolyTime (fun x : ℕ × ℕ => (x.1 + 1, x.2)) (encProd encUnary encUnary)
      (encProd encUnary encUnary) := by polytime
  have a2 : ComputableInPolyTime (fun x : ℕ × ℕ => ([(-s, [x.1 + 2])] : Poly)) (encProd encUnary encUnary)
      encPoly := by polytime
  have c := ComputableInPolyTime.snd (encProd encUnary encUnary) encCorner
  exact (ComputableInPolyTime.listAppend encMono).comp ((f.comp (a.prod ((ComputableInPolyTime.fst _ _).comp c))).prod
    ((ComputableInPolyTime.listAppend encMono).comp
      ((f.comp ((a1.comp a).prod ((ComputableInPolyTime.snd _ _).comp c))).prod (a2.comp a))))

theorem computable_sidePolys (s : ℤ) : ComputableInPolyTime
    (fun x : ℕ × (Item × ℕ) => sidePolys s x.1 x.2) (encProd encUnary (encProd encItem encUnary))
      (encList encPoly) := by
  have a : ComputableInPolyTime (fun x : ℕ × (Item × ℕ) => (x.1, x.2.2))
      (encProd encUnary (encProd encItem encUnary)) (encProd encUnary encUnary) := by polytime
  have c1 : ComputableInPolyTime (fun x : ℕ × (Item × ℕ) => x.2.1.1.1)
      (encProd encUnary (encProd encItem encUnary)) encCorner := by polytime
  have c2 : ComputableInPolyTime (fun x : ℕ × (Item × ℕ) => x.2.1.1.2.1)
      (encProd encUnary (encProd encItem encUnary)) encCorner := by polytime
  have c3 : ComputableInPolyTime (fun x : ℕ × (Item × ℕ) => x.2.1.1.2.2)
      (encProd encUnary (encProd encItem encUnary)) encCorner := by polytime
  have l : ComputableInPolyTime (fun x : Poly × Poly × Poly => [x.1, x.2.1, x.2.2])
      (encProd encPoly (encProd encPoly encPoly)) (encList encPoly) := by polytime
  have p := computable_sidePoly s
  exact l.comp ((p.comp (a.prod c1)).prod ((p.comp (a.prod c2)).prod (p.comp (a.prod c3))))

theorem computable_pairPolys : ComputableInPolyTime
    (fun x : ℕ × ((Item × ℕ) × (Item × ℕ)) => pairPolys x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd (encProd encItem encUnary) (encProd encItem encUnary))) (encList encPoly) := by
  have h : ComputableInPolyTime (fun a : ℕ => ([[(1, [a, a]), (1, [a + 1, a + 1]), (-1, [])]] : List Poly))
      encUnary (encList encPoly) := by polytime
  have a := ComputableInPolyTime.fst encUnary (encProd (encProd encItem encUnary) (encProd encItem encUnary))
  have xy := ComputableInPolyTime.snd encUnary (encProd (encProd encItem encUnary) (encProd encItem encUnary))
  have s1 := (computable_sidePolys 1).comp (a.prod ((ComputableInPolyTime.fst _ _).comp xy))
  have s2 := (computable_sidePolys (-1)).comp (a.prod ((ComputableInPolyTime.snd _ _).comp xy))
  exact (ComputableInPolyTime.listAppend encPoly).comp ((h.comp a).prod
    ((ComputableInPolyTime.listAppend encPoly).comp (s1.prod s2)))

attribute [local irreducible] itemPolys pairPolys itemsOf

theorem computable_systemOf : ComputableInPolyTime (fun x : ℕ × List (Item × ℕ) => systemOf x.1 x.2)
    (encProd encUnary (encList (encProd encItem encUnary))) (encList encPoly) := by
  have T := ComputableInPolyTime.snd encUnary (encList (encProd encItem encUnary))
  have h1 : ComputableInPolyTime (fun x : ℕ × List (Item × ℕ) => x.2.flatMap fun y => itemPolys y.1 y.2)
      (encProd encUnary (encList (encProd encItem encUnary))) (encList encPoly) :=
    ComputableInPolyTime.flatMapWithInput T (computable_itemPolys.comp (.snd _ _))
  have idx : ComputableInPolyTime (fun x : ℕ × (ℕ × ℕ) => 2 * x.1 + 3 * (x.2.1 * x.1 + x.2.2))
      (encProd encUnary (encProd encUnary encUnary)) encUnary := by polytime
  have lt : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.1 < x.2)) (encProd encUnary encUnary) encBool := by
    polytime
  have h3 : ComputableInPolyTime (fun x : ((ℕ × List (Item × ℕ)) × (Item × ℕ)) × (Item × ℕ) =>
      if x.1.2.2 < x.2.2 then pairPolys (2 * x.1.1.1 + 3 * (x.1.2.2 * x.1.1.1 + x.2.2)) x.1.2 x.2 else [])
      (encProd (encProd (encProd encUnary (encList (encProd encItem encUnary))) (encProd encItem encUnary))
        (encProd encItem encUnary)) (encList encPoly) := by
    have f := ComputableInPolyTime.fst (encProd (encProd encUnary (encList (encProd encItem encUnary)))
      (encProd encItem encUnary)) (encProd encItem encUnary)
    have y := ComputableInPolyTime.snd (encProd (encProd encUnary (encList (encProd encItem encUnary)))
      (encProd encItem encUnary)) (encProd encItem encUnary)
    have x := (ComputableInPolyTime.snd _ _).comp f
    have n := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp f)
    have i := (ComputableInPolyTime.snd _ _).comp x
    have j := (ComputableInPolyTime.snd _ _).comp y
    have r := (lt.comp (i.prod j)).ite
      (computable_pairPolys.comp ((idx.comp (n.prod (i.prod j))).prod (x.prod y))) (.const [])
    refine (congrArg (fun g => ComputableInPolyTime g _ (encList encPoly)) (funext fun x => ?_)).mpr r
    simp only [Function.comp_apply, decide_eq_true_eq]
  have h2 : ComputableInPolyTime (fun x : ℕ × List (Item × ℕ) => x.2.flatMap fun y => x.2.flatMap fun z =>
      if y.2 < z.2 then pairPolys (2 * x.1 + 3 * (y.2 * x.1 + z.2)) y z else [])
      (encProd encUnary (encList (encProd encItem encUnary))) (encList encPoly) :=
    ComputableInPolyTime.flatMapWithInput T (ComputableInPolyTime.flatMapWithInput (T.comp (.fst _ _)) h3)
  exact (ComputableInPolyTime.listAppend encPoly).comp (h1.prod h2)

/-- Test whether an instance consists of isosceles right triangles. -/
def validTest (I : Instance) : Bool := (I.shiftable.all fun t => decide t.1.Valid) && I.rotatable.all fun t =>
  decide t.Valid

theorem validTest_iff {I : Instance} : validTest I = true ↔ I.Valid := by
  simp [validTest, Instance.Valid]

theorem computable_validTest : ComputableInPolyTime validTest encInstance encBool := by
  have v : ComputableInPolyTime (fun t : Triangle => decide t.Valid) encTriangle encBool := by
    have h : ComputableInPolyTime (fun t : Triangle =>
        (!decide (t.p.1 - t.apex.1 = 0) || !decide (t.p.2 - t.apex.2 = 0)) &&
        (decide ((t.p.1 - t.apex.1) * (t.q.1 - t.apex.1) + (t.p.2 - t.apex.2) * (t.q.2 - t.apex.2) = 0) &&
          decide ((t.p.1 - t.apex.1) * (t.p.1 - t.apex.1) + (t.p.2 - t.apex.2) * (t.p.2 - t.apex.2) =
            (t.q.1 - t.apex.1) * (t.q.1 - t.apex.1) + (t.q.2 - t.apex.2) * (t.q.2 - t.apex.2))))
        encTriangle encBool := by polytime
    refine (congrArg (fun g => ComputableInPolyTime g encTriangle encBool) (funext fun t => ?_)).mpr h
    rw [Bool.eq_iff_iff]
    simp only [Triangle.Valid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, ne_eq, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero,
      not_and_or, sq]
  have s : ComputableInPolyTime (fun I : Instance => I.shiftable) encInstance
      (encList (encProd encTriangle encPoint)) := by polytime
  have r : ComputableInPolyTime (fun I : Instance => I.rotatable) encInstance (encList encTriangle) := by
    polytime
  have h1 : ComputableInPolyTime (fun I : Instance => I.shiftable.all fun t => decide t.1.Valid) encInstance
      encBool :=
    ComputableInPolyTime.allWith (test := fun x : Bool × (Triangle × (ℕ × ℕ)) => decide x.2.1.Valid)
      (v.comp ((ComputableInPolyTime.fst _ _).comp (.snd encBool _))) (.const true) s
  have h2 : ComputableInPolyTime (fun I : Instance => I.rotatable.all fun t => decide t.Valid) encInstance
      encBool :=
    ComputableInPolyTime.allWith (test := fun x : Bool × Triangle => decide x.2.Valid)
      (v.comp (.snd encBool _)) (.const true) r
  exact ComputableInPolyTime.bool_and' h1 h2

/-- **Lemma 6.4.** -/
theorem realTriangularDoorPlacement_mem_existsR' : RealTriangularDoorPlacement ∈ ExistsR encInstance := by
  refine mem_existsR_of_polySystem (fun I => if validTest I = true then
    systemOf (itemsOf I).length (itemsOf I).zipIdx else [[(-1, [])]]) ?_ fun I => ?_
  · have z := (ComputableInPolyTime.zipIdx encItem).comp computable_itemsOf
    have n := (ComputableInPolyTime.length_list encItem).comp computable_itemsOf
    exact computable_validTest.ite (computable_systemOf.comp (n.prod z)) (.const _)
  · by_cases h : validTest I = true
    · simp only [h, ite_true]
      exact realPlacement_iff (validTest_iff.1 h)
    · simp only [h]
      refine iff_of_false (fun hI => h (validTest_iff.2 hI.1)) ?_
      rintro ⟨x, hx⟩
      have := hx _ (List.mem_singleton_self _)
      norm_num [Poly.eval, evalMono] at this

end Doors.Real
