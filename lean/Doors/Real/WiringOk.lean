import Doors.Real.Wiring

/-!
# The wires describe the constraint system
-/

namespace Doors.Real.Wiring

open Cslib.Complexity

variable {I : DrawnETRInv}

theorem constraintVars_eq (I : DrawnETRInv) : I.system.constraintVars = (I.system.one.map fun x => [x]) ++
    ((sums I).map fun s => [s.1.1.1, s.1.1.2, s.1.2].dedup) ++ (prods I).map fun s => [s.1.1, s.1.2].dedup := by
  simp only [ETRInv.constraintVars, sums, prods, List.map_append, List.map_map]
  rfl

theorem mem_edges {x k : ℕ} (hk : k < I.system.constraintVars.length) (hx : x ∈ I.system.constraintVars[k]) :
    (x, I.system.numVars + k) ∈ I.system.incidenceGraph.edges := by
  simp only [ETRInv.incidenceGraph, List.mem_flatMap, List.mem_map]
  exact ⟨(I.system.constraintVars[k], k), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk), x, hx, rfl⟩

theorem sum_edge {s : ((ℕ × ℕ) × ℕ) × Bool} {k : ℕ} (hs : (s, k) ∈ (sums I).zipIdx) {x : ℕ}
    (hx : x ∈ [s.1.1.1, s.1.1.2, s.1.2]) :
    (x, I.system.numVars + I.system.one.length + k) ∈ I.system.incidenceGraph.edges := by
  have h := List.mk_mem_zipIdx_iff_getElem?.1 hs
  obtain ⟨hk, h⟩ := List.getElem?_eq_some_iff.1 h
  have e := constraintVars_eq I
  have hl : I.system.one.length + k < I.system.constraintVars.length := by rw [e]; simp; omega
  rw [Nat.add_assoc]
  refine mem_edges hl ?_
  simp only [e]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map, h]
  exact List.mem_dedup.2 hx

theorem prod_edge {s : (ℕ × ℕ) × Bool} {k : ℕ} (hs : (s, k) ∈ (prods I).zipIdx) {x : ℕ}
    (hx : x ∈ [s.1.1, s.1.2]) :
    (x, I.system.numVars + (I.system.one.length + (sums I).length) + k) ∈ I.system.incidenceGraph.edges := by
  have h := List.mk_mem_zipIdx_iff_getElem?.1 hs
  obtain ⟨hk, h⟩ := List.getElem?_eq_some_iff.1 h
  have e := constraintVars_eq I
  have hl : I.system.one.length + (sums I).length + k < I.system.constraintVars.length := by rw [e]; simp; omega
  rw [Nat.add_assoc]
  refine mem_edges hl ?_
  simp only [e]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_append, List.length_map, Nat.add_sub_cancel_left, List.getElem_map, h]
  exact List.mem_dedup.2 hx

theorem sumCon_ok {s : ((ℕ × ℕ) × ℕ) × Bool} {k : ℕ} (hs : (s, k) ∈ (sums I).zipIdx) : ConOk I (sumCon I (s, k)) := by
  have h0 := sum_edge hs (x := s.1.1.1) (by simp)
  have h1 := sum_edge hs (x := s.1.1.2) (by simp)
  have h2 := sum_edge hs (x := s.1.2) (by simp)
  have e : (sumCon I (s, k)).slots = [(s.1.1.1, s.2, 0), (s.1.1.2, s.2, 1), (s.1.2, !s.2, 2)] := rfl
  have key : ∀ a0 a1 a2 : ℕ, a0 % 4 = 1 → a1 % 4 = 2 → a2 % 4 = 3 →
      let mn := low a0 (low a1 a2)
      let mx := high a0 (high a1 a2)
      let mid := a0 + a1 + a2 - mn - mx
      (a0 = mn ∨ a1 = mn ∨ a2 = mn) ∧ (a0 = mx ∨ a1 = mx ∨ a2 = mx) ∧ (a0 = mid ∨ a1 = mid ∨ a2 = mid) ∧
        (mn < mid ∧ mid < mx) ∧ (a0 = mn ∨ a0 = mx ∨ a0 = mid) ∧ (a1 = mn ∨ a1 = mx ∨ a1 = mid) ∧
          (a2 = mn ∨ a2 = mx ∨ a2 = mid) := by
    intro a0 a1 a2 m0 m1 m2
    simp only [low, high]
    split_ifs <;> omega
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key (wireCol I s.1.1.1 (sumCon I (s, k)).c 0)
    (wireCol I s.1.1.2 (sumCon I (s, k)).c 1) (wireCol I s.1.2 (sumCon I (s, k)).c 2)
    (by simp only [wireCol]; omega) (by simp only [wireCol]; omega) (by simp only [wireCol]; omega)
  constructor
  · rw [e]; intro s' hs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    exacts [h0, h1, h2]
  · rw [e]; simp
  · rw [e]; intro s' h' s'' h'' he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h' h''
    rcases h' with rfl | rfl | rfl <;> rcases h'' with rfl | rfl | rfl <;> simp at he ⊢
  · rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]; exact k1
  · rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]; exact k2
  · intro _; rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]; exact k3
  · exact k4
  · rw [e]; intro s' hs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact k5.imp id (.imp id fun h => ⟨rfl, h⟩)
    · exact k6.imp id (.imp id fun h => ⟨rfl, h⟩)
    · exact k7.imp id (.imp id fun h => ⟨rfl, h⟩)

theorem prodCon_ok {s : (ℕ × ℕ) × Bool} {k : ℕ} (hs : (s, k) ∈ (prods I).zipIdx) : ConOk I (prodCon I (s, k)) := by
  have h0 := prod_edge hs (x := s.1.1) (by simp)
  have h1 := prod_edge hs (x := s.1.2) (by simp)
  have e : (prodCon I (s, k)).slots = [(s.1.1, s.2, 0), (s.1.2, s.2, 2)] := rfl
  have key : ∀ a0 a1 : ℕ, a0 % 4 = 1 → a1 % 4 = 3 →
      (a0 = low a0 a1 ∨ a1 = low a0 a1) ∧ (a0 = high a0 a1 ∨ a1 = high a0 a1) ∧
        (low a0 a1 < low a0 a1 + 1 ∧ low a0 a1 + 1 < high a0 a1) ∧ (a0 = low a0 a1 ∨ a0 = high a0 a1) ∧
          (a1 = low a0 a1 ∨ a1 = high a0 a1) := by
    intro a0 a1 m0 m1
    simp only [low, high]
    split <;> omega
  obtain ⟨k1, k2, k4, k5, k6⟩ := key (wireCol I s.1.1 (prodCon I (s, k)).c 0)
    (wireCol I s.1.2 (prodCon I (s, k)).c 2) (by simp only [wireCol]; omega) (by simp only [wireCol]; omega)
  constructor
  · rw [e]; intro s' hs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    exacts [h0, h1]
  · rw [e]; simp
  · rw [e]; intro s' h' s'' h'' he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h' h''
    rcases h' with rfl | rfl <;> rcases h'' with rfl | rfl <;> simp at he ⊢
  · rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]; exact k1
  · rw [e]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]; exact k2
  · intro h; exact absurd h (by simp [prodCon])
  · exact k4
  · rw [e]; intro s' hs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact k5.imp id .inl
    · exact k6.imp id .inl

/-- Where the constraints come from. -/
theorem mem_cons {d : Con} (hd : d ∈ cons I) : (∃ s k, (s, k) ∈ (sums I).zipIdx ∧ d = sumCon I (s, k)) ∨
    ∃ s k, (s, k) ∈ (prods I).zipIdx ∧ d = prodCon I (s, k) := by
  simp only [cons, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨⟨s, k⟩, h, rfl⟩ | ⟨⟨s, k⟩, h, rfl⟩
  · exact .inl ⟨s, k, h, rfl⟩
  · exact .inr ⟨s, k, h, rfl⟩

theorem cons_ok : ∀ d ∈ cons I, ConOk I d := by
  intro d hd
  rcases mem_cons hd with ⟨s, k, h, rfl⟩ | ⟨s, k, h, rfl⟩
  exacts [sumCon_ok h, prodCon_ok h]

theorem zipIdx_inj {α : Type*} {l : List α} {a b : α} {k : ℕ} (h : (a, k) ∈ l.zipIdx) (h' : (b, k) ∈ l.zipIdx) :
    a = b := by
  have h := List.mk_mem_zipIdx_iff_getElem?.1 h
  have h' := List.mk_mem_zipIdx_iff_getElem?.1 h'
  exact Option.some.inj (h.symm.trans h')

theorem zipIdx_lt {α : Type*} {l : List α} {a : α} {k : ℕ} (h : (a, k) ∈ l.zipIdx) : k < l.length :=
  (List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 h)).1

theorem cons_inj : ∀ d ∈ cons I, ∀ d' ∈ cons I, d.c = d'.c → d = d' := by
  intro d hd d' hd' h
  rcases mem_cons hd with ⟨s, k, h1, rfl⟩ | ⟨s, k, h1, rfl⟩ <;>
    rcases mem_cons hd' with ⟨s', k', h1', rfl⟩ | ⟨s', k', h1', rfl⟩ <;> simp only [sumCon, prodCon] at h
  · obtain rfl : k = k' := by omega
    rw [zipIdx_inj h1 h1']
  · have := zipIdx_lt h1; omega
  · have := zipIdx_lt h1'; omega
  · obtain rfl : k = k' := by omega
    rw [zipIdx_inj h1 h1']

theorem cons_vars (hv : I.system.Valid) : ∀ d ∈ cons I, ∀ s ∈ d.slots,
    s.1 < I.system.numVars ∧ I.system.numVars ≤ d.c := by
  intro d hd s hs
  have he := (cons_ok d hd).edges s hs
  constructor
  · simp only [ETRInv.incidenceGraph, List.mem_flatMap, List.mem_map] at he
    obtain ⟨⟨l, k⟩, h1, x, h2, h3⟩ := he
    have := hv l (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 h1)) x h2
    rw [← (Prod.ext_iff.1 h3).1]
    exact this
  · rcases mem_cons hd with ⟨s, k, h1, rfl⟩ | ⟨s, k, h1, rfl⟩ <;> simp only [sumCon, prodCon] <;> omega

/-- The number of columns of the grid. -/
def gridCols (I : DrawnETRInv) : ℕ := 4 * I.columns.length + 1

theorem wires_bounded (hd : (drawing I).IsVisibilityDrawing) :
    Bounded (wires I) (gridCols I) (size I) := by
  intro w hw
  obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 hw
  obtain ⟨s, h3, rfl⟩ := List.mem_map.1 h2
  obtain ⟨-, -, -, f1, f2, -⟩ := edge_facts hd ((cons_ok d h1).edges s h3)
  refine ⟨row_lt_size f1, row_lt_size f2, ?_⟩
  have := rank_le_length (I := I) ((barOf I s.1).right + 1)
  simp only [mkWire, right, gridCols]
  omega

theorem good (hv : I.system.Valid) (hd : (drawing I).IsVisibilityDrawing) : Good (wires I) :=
  wires_good hd cons_ok cons_inj (cons_vars hv)

/-! ### Solutions -/

theorem Product.symm {ge : Bool} {p q : ℝ} (h : Product ge p q) : Product ge q p := by
  cases ge <;> simp only [Product, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> linarith

/-- The value of an occurrence. -/
noncomputable def slotVal (I : DrawnETRInv) (t : ℕ → ℝ) (s : ℕ × Bool × ℕ) : ℝ :=
  if s.2.1 = true then 7 - t (row I s.1) else t (row I s.1)

theorem sv_mkWire (t : ℕ → ℝ) (d : Con) (s : ℕ × Bool × ℕ) : sv t (mkWire I d s) = slotVal I t s := rfl

/-- The conditions of the wires are the conditions of the constraints. -/
theorem sat_iff (hv : I.system.Valid) (hd : (drawing I).IsVisibilityDrawing) (t : ℕ → ℝ) :
    Sat (wires I) t ↔ (∀ r, 0 ≤ t r ∧ t r ≤ 7) ∧
      (∀ d ∈ cons I, ∀ s ∈ d.slots, s.1 ∈ I.system.one → t (row I s.1) = 1) ∧
      (∀ s ∈ sums I, slotVal I t (s.1.1.1, s.2, 0) + slotVal I t (s.1.1.2, s.2, 1) + slotVal I t (s.1.2, !s.2, 2) ≤
        if s.2 = true then 15 else 6) ∧
      ∀ s ∈ prods I, Product s.2 (slotVal I t (s.1.1, s.2, 0)) (slotVal I t (s.1.2, s.2, 2)) := by
  have hG := good hv hd
  have mem {w : Wire} (hw : w ∈ wires I) : ∃ d ∈ cons I, ∃ s ∈ d.slots, w = mkWire I d s := by
    obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 hw
    obtain ⟨s, h3, rfl⟩ := List.mem_map.1 h2
    exact ⟨d, h1, s, h3, rfl⟩
  have mem' {d : Con} (h1 : d ∈ cons I) {s : ℕ × Bool × ℕ} (h2 : s ∈ d.slots) : mkWire I d s ∈ wires I :=
    List.mem_flatMap.2 ⟨d, h1, List.mem_map_of_mem h2⟩
  have same {d d' : Con} (h1 : d ∈ cons I) (h1' : d' ∈ cons I) {s s' : ℕ × Bool × ℕ} (h2 : s ∈ d.slots)
      (h2' : s' ∈ d'.slots) (h : (mkWire I d s).b = (mkWire I d' s').b) : d = d' :=
    cons_inj d h1 d' h1' (row_inj (edge_facts hd ((cons_ok d h1).edges s h2)).2.2.2.2.1
      (edge_facts hd ((cons_ok d' h1').edges s' h2')).2.2.2.2.1 h)
  -- a sum does not depend on the order
  have perm {s : ((ℕ × ℕ) × ℕ) × Bool} {k : ℕ} (hs : (s, k) ∈ (sums I).zipIdx) {u v w : Wire}
      (hu : u ∈ wires I) (hv : v ∈ wires I) (hw : w ∈ wires I) (bu : u.b = row I (sumCon I (s, k)).c)
      (bv : v.b = row I (sumCon I (s, k)).c) (bw : w.b = row I (sumCon I (s, k)).c)
      (pu : u.pos = 0) (pv : v.pos = 1) (pw : w.pos = 2) : sv t u + sv t v + sv t w =
        slotVal I t (s.1.1.1, s.2, 0) + slotVal I t (s.1.1.2, s.2, 1) + slotVal I t (s.1.2, !s.2, 2) := by
    have hd0 : sumCon I (s, k) ∈ cons I := List.mem_append_left _ (List.mem_map_of_mem hs)
    have e : (sumCon I (s, k)).slots = [(s.1.1.1, s.2, 0), (s.1.1.2, s.2, 1), (s.1.2, !s.2, 2)] := rfl
    obtain ⟨d1, a1, s1, b1, rfl⟩ := mem hu
    obtain ⟨d2, a2, s2, b2, rfl⟩ := mem hv
    obtain ⟨d3, a3, s3, b3, rfl⟩ := mem hw
    have m0 : (s.1.1.1, s.2, 0) ∈ (sumCon I (s, k)).slots := by rw [e]; simp
    obtain rfl := same a1 hd0 b1 m0 bu
    obtain rfl := same a2 hd0 b2 m0 bv
    obtain rfl := same a3 hd0 b3 m0 bw
    have n12 : s1 ≠ s2 := by rintro rfl; omega
    have n13 : s1 ≠ s3 := by rintro rfl; omega
    have n23 : s2 ≠ s3 := by rintro rfl; omega
    simp only [sv_mkWire]
    rw [e] at b1 b2 b3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at b1 b2 b3
    rcases b1 with rfl | rfl | rfl <;> rcases b2 with rfl | rfl | rfl <;> rcases b3 with rfl | rfl | rfl <;>
      first | exact absurd rfl n12 | exact absurd rfl n13 | exact absurd rfl n23 | ring
  have perm2 {s : (ℕ × ℕ) × Bool} {k : ℕ} (hs : (s, k) ∈ (prods I).zipIdx) {u w : Wire}
      (hu : u ∈ wires I) (hw : w ∈ wires I) (bu : u.b = row I (prodCon I (s, k)).c)
      (bw : w.b = row I (prodCon I (s, k)).c) (pu : u.pos = 0) (pw : w.pos = 2) :
      Product s.2 (sv t u) (sv t w) ↔ Product s.2 (slotVal I t (s.1.1, s.2, 0)) (slotVal I t (s.1.2, s.2, 2)) := by
    have hd0 : prodCon I (s, k) ∈ cons I := List.mem_append_right _ (List.mem_map_of_mem hs)
    have e : (prodCon I (s, k)).slots = [(s.1.1, s.2, 0), (s.1.2, s.2, 2)] := rfl
    obtain ⟨d1, a1, s1, b1, rfl⟩ := mem hu
    obtain ⟨d3, a3, s3, b3, rfl⟩ := mem hw
    have m0 : (s.1.1, s.2, 0) ∈ (prodCon I (s, k)).slots := by rw [e]; simp
    obtain rfl := same a1 hd0 b1 m0 bu
    obtain rfl := same a3 hd0 b3 m0 bw
    have n13 : s1 ≠ s3 := by rintro rfl; omega
    simp only [sv_mkWire]
    rw [e] at b1 b3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at b1 b3
    rcases b1 with rfl | rfl <;> rcases b3 with rfl | rfl <;>
      first | exact absurd rfl n13 | exact Iff.rfl | exact ⟨Product.symm, Product.symm⟩
  have idx {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ k, (a, k) ∈ l.zipIdx := by
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem h
    exact ⟨k, List.mk_mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem hk, e])⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun d hd s hs ho => h2 _ (mem' hd hs) (by simpa [mkWire] using ho), fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨k, hk⟩ := idx hs
      have hd0 : sumCon I (s, k) ∈ cons I := List.mem_append_left _ (List.mem_map_of_mem hk)
      have m0 : mkWire I (sumCon I (s, k)) (s.1.1.1, s.2, 0) ∈ wires I := mem' hd0 (by simp [sumCon])
      obtain ⟨u, hu, bu, pu⟩ := hG.pos_ex _ m0 0 (.inl rfl)
      obtain ⟨v, hv, bv, pv⟩ := hG.pos_ex _ m0 1 (.inr (.inr ⟨rfl, rfl⟩))
      obtain ⟨w, hw, bw, pw⟩ := hG.pos_ex _ m0 2 (.inr (.inl rfl))
      obtain ⟨-, c1, c2⟩ := hG.con u hu _ m0 bu
      have := h3 u hu v hv w hw (bv.trans bu.symm) (bw.trans bu.symm) pu pv pw c1
      rw [perm hk hu hv hw bu bv bw pu pv pw, c2] at this
      exact this
    · obtain ⟨k, hk⟩ := idx hs
      have hd0 : prodCon I (s, k) ∈ cons I := List.mem_append_right _ (List.mem_map_of_mem hk)
      have m0 : mkWire I (prodCon I (s, k)) (s.1.1, s.2, 0) ∈ wires I := mem' hd0 (by simp [prodCon])
      obtain ⟨u, hu, bu, pu⟩ := hG.pos_ex _ m0 0 (.inl rfl)
      obtain ⟨w, hw, bw, pw⟩ := hG.pos_ex _ m0 2 (.inr (.inl rfl))
      obtain ⟨-, c1, c2⟩ := hG.con u hu _ m0 bu
      have := h4 u hu w hw (bw.trans bu.symm) pu pw c1
      rw [c2] at this
      exact (perm2 hk hu hw bu bw pu pw).1 this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun w hw ho => ?_, fun u hu v hv w hw bv bw pu pv pw hs => ?_, fun u hu w hw bw pu pw hs => ?_⟩
    · obtain ⟨d, a1, s, a2, rfl⟩ := mem hw
      exact h2 d a1 s a2 (by simpa [mkWire] using ho)
    · obtain ⟨d, a1, s, a2, rfl⟩ := mem hu
      rcases mem_cons a1 with ⟨s', k, h, rfl⟩ | ⟨s', k, h, rfl⟩
      · rw [perm h hu hv hw rfl bv bw pu pv pw]
        exact h3 s' (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 h))
      · simp [mkWire, prodCon] at hs
    · obtain ⟨d, a1, s, a2, rfl⟩ := mem hu
      rcases mem_cons a1 with ⟨s', k, h, rfl⟩ | ⟨s', k, h, rfl⟩
      · simp [mkWire, sumCon] at hs
      · exact (perm2 h hu hw rfl bw pu pw).2 (h4 s' (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 h)))

/-- One constraint in terms of the values of the variables. -/
theorem sum_solution {ge : Bool} {a b c : ℝ} : ((if ge = true then 7 - (2 * a - 1) else 2 * a - 1) +
    (if ge = true then 7 - (2 * b - 1) else 2 * b - 1) + (if (!ge) = true then 7 - (2 * c - 1) else 2 * c - 1) ≤
      if ge = true then 15 else 6) ↔ if ge = true then c ≤ a + b else a + b ≤ c := by
  cases ge <;> simp <;> constructor <;> intro h <;> linarith

theorem prod_solution {ge : Bool} {a b : ℝ} : Product ge (if ge = true then 7 - (2 * a - 1) else 2 * a - 1)
    (if ge = true then 7 - (2 * b - 1) else 2 * b - 1) ↔ if ge = true then 1 ≤ a * b else a * b ≤ 1 := by
  cases ge <;> simp only [Product, Bool.false_eq_true, ite_false, ite_true] <;> constructor <;> intro h <;> linarith

/-- The constraints of the system by kinds. -/
theorem solution_iff (v : ℕ → ℝ) : I.system.Solution v ↔ (∀ x < I.system.numVars, 1 / 2 ≤ v x ∧ v x ≤ 4) ∧
    (∀ x ∈ I.system.one, v x = 1) ∧
    (∀ s ∈ sums I, if s.2 = true then v s.1.2 ≤ v s.1.1.1 + v s.1.1.2 else v s.1.1.1 + v s.1.1.2 ≤ v s.1.2) ∧
    ∀ s ∈ prods I, if s.2 = true then 1 ≤ v s.1.1 * v s.1.2 else v s.1.1 * v s.1.2 ≤ 1 := by
  simp only [ETRInv.Solution, sums, prods, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rintro s (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · simpa using h3 c hc
      · simpa using h4 c hc
    · rintro s (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · simpa using h5 c hc
      · simpa using h6 c hc
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun c hc => by simpa using h3 _ (.inl ⟨c, hc, rfl⟩), fun c hc => by simpa using h3 _ (.inr ⟨c, hc, rfl⟩),
      fun c hc => by simpa using h4 _ (.inl ⟨c, hc, rfl⟩), fun c hc => by simpa using h4 _ (.inr ⟨c, hc, rfl⟩)⟩

/-- **The wires have a solution if and only if the system has one.** -/
theorem exists_sat_iff (hv : I.system.Valid) (hd : (drawing I).IsVisibilityDrawing) :
    (∃ t, Sat (wires I) t) ↔ ∃ v, I.system.Solution v := by
  have vars : (∀ s ∈ sums I, s.1.1.1 < I.system.numVars ∧ s.1.1.2 < I.system.numVars ∧ s.1.2 < I.system.numVars) ∧
      ∀ s ∈ prods I, s.1.1 < I.system.numVars ∧ s.1.2 < I.system.numVars := by
    have e := constraintVars_eq I
    constructor
    · intro s hs
      have h := hv [s.1.1.1, s.1.1.2, s.1.2].dedup (by
        rw [e]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hs)))
      exact ⟨h _ (List.mem_dedup.2 (by simp)), h _ (List.mem_dedup.2 (by simp)), h _ (List.mem_dedup.2 (by simp))⟩
    · intro s hs
      have h := hv [s.1.1, s.1.2].dedup (by rw [e]; exact List.mem_append_right _ (List.mem_map_of_mem hs))
      exact ⟨h _ (List.mem_dedup.2 (by simp)), h _ (List.mem_dedup.2 (by simp))⟩
  have hsz {x : ℕ} (hx : x < I.system.numVars) : x < size I := by rw [size_eq hd]; omega
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨h1, h2, h3, h4⟩ := (sat_iff hv hd t).1 ht
    classical
    let v : ℕ → ℝ := fun x => if x ∈ I.system.one then 1 else (1 + t (row I x)) / 2
    have key {d : Con} (hd : d ∈ cons I) {s : ℕ × Bool × ℕ} (hs : s ∈ d.slots) : t (row I s.1) = 2 * v s.1 - 1 := by
      by_cases ho : s.1 ∈ I.system.one
      · simp only [v, ite_eq_left ho]; rw [h2 d hd s hs ho]; norm_num
      · simp only [v, ite_eq_right ho]; ring
    refine ⟨v, (solution_iff v).2 ⟨fun x _ => ?_, fun x hx => ite_eq_left hx, fun s hs => ?_, fun s hs => ?_⟩⟩
    · by_cases ho : x ∈ I.system.one
      · simp only [v, ite_eq_left ho]; norm_num
      · have := h1 (row I x)
        simp only [v, ite_eq_right ho]
        constructor <;> linarith
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem hs
      have hk' : (s, k) ∈ (sums I).zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem hk, e])
      have hd0 : sumCon I (s, k) ∈ cons I := List.mem_append_left _ (List.mem_map_of_mem hk')
      have a0 := key hd0 (s := (s.1.1.1, s.2, 0)) (by simp [sumCon])
      have a1 := key hd0 (s := (s.1.1.2, s.2, 1)) (by simp [sumCon])
      have a2 := key hd0 (s := (s.1.2, !s.2, 2)) (by simp [sumCon])
      have := h3 s hs
      simp only [slotVal] at this a0 a1 a2
      rw [a0, a1, a2] at this
      exact sum_solution.1 this
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem hs
      have hk' : (s, k) ∈ (prods I).zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem hk, e])
      have hd0 : prodCon I (s, k) ∈ cons I := List.mem_append_right _ (List.mem_map_of_mem hk')
      have a0 := key hd0 (s := (s.1.1, s.2, 0)) (by simp [prodCon])
      have a1 := key hd0 (s := (s.1.2, s.2, 2)) (by simp [prodCon])
      have := h4 s hs
      simp only [slotVal] at this a0 a1
      rw [a0, a1] at this
      exact prod_solution.1 this
  · rintro ⟨v, hs⟩
    obtain ⟨h1, h2, h3, h4⟩ := (solution_iff v).1 hs
    classical
    let t : ℕ → ℝ := fun r => if h : ∃ x < I.system.numVars, row I x = r then 2 * v h.choose - 1 else 0
    have key {x : ℕ} (hx : x < I.system.numVars) : t (row I x) = 2 * v x - 1 := by
      have h : ∃ x' < I.system.numVars, row I x' = row I x := ⟨x, hx, rfl⟩
      have e := row_inj (hsz h.choose_spec.1) (hsz hx) h.choose_spec.2
      simp only [t, dite_eq_left h, e]
    refine ⟨t, (sat_iff hv hd t).2 ⟨fun r => ?_, fun d hd s hs ho => ?_, fun s hs => ?_, fun s hs => ?_⟩⟩
    · by_cases h : ∃ x < I.system.numVars, row I x = r
      · obtain ⟨x, hx, rfl⟩ := h
        rw [key hx]
        have := h1 x hx
        constructor <;> linarith
      · simp only [t, dite_eq_right h]; norm_num
    · rw [key (cons_vars hv d hd s hs).1, h2 _ ho]; norm_num
    · obtain ⟨a0, a1, a2⟩ := vars.1 s hs
      simp only [slotVal]
      rw [key a0, key a1, key a2]
      exact sum_solution.2 (h3 s hs)
    · obtain ⟨a0, a1⟩ := vars.2 s hs
      simp only [slotVal]
      rw [key a0, key a1]
      exact prod_solution.2 (h4 s hs)

end Doors.Real.Wiring
