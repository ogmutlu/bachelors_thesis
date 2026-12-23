import Doors.ETR.Grid

/-!
# The drawing of a grid is a visibility drawing
-/

namespace Doors.ETR.StageB

open Doors Doors.ETR

section

variable {R C : ℕ} {K : ℕ → ℕ → TK}

variable (R C K) in
/-- The drawn incidence graph. -/
abbrev dg : DrawnGraph := ⟨(system R C K).incidenceGraph, (drawn R C K).bars, (drawn R C K).columns⟩

theorem vertices_eq : (system R C K).incidenceGraph.vertices = List.range (count R C + (allRecs R C K).length) := by
  simp only [ETRInv.incidenceGraph, constraintVars_eq, List.length_map]
  rfl

theorem dg_bar {v : ℕ} (hv : v < count R C + (allRecs R C K).length) :
    (dg R C K).bar v = (drawn R C K).bars.getD v default := by
  have h1 : (List.range (count R C + (allRecs R C K).length)).idxOf v = v := by
    have := (List.nodup_range (n := count R C + (allRecs R C K).length)).idxOf_getElem v (by simpa using hv)
    simpa using this
  rw [DrawnGraph.bar]
  rw [vertices_eq, h1]

theorem bar_var {v : ℕ} (hv : v < count R C) : (dg R C K).bar v = barOf R C K v := by
  rw [dg_bar (by omega), List.getD_eq_getElem _ _ (by simp [drawn]; omega)]
  simp only [drawn]
  rw [List.getElem_append_left (by simpa using hv), List.getElem_map, List.getElem_range]

theorem bar_con {j : ℕ} (hj : j < (allRecs R C K).length) :
    (dg R C K).bar (count R C + j) = gbar R (allRecs R C K)[j] := by
  rw [dg_bar (by omega), List.getD_eq_getElem _ _ (by simp [drawn]; omega)]
  simp only [drawn]
  rw [List.getElem_append_right (by simp), List.getElem_map]
  simp

theorem place_apart_local {e w : ℕ} {b b' : ℕ × ℕ × ℕ} (h : Apart b b') : BarApart (place R e w b) (place R e w b') := by
  intro hh
  simp only [place] at hh ⊢
  rcases h (by omega) with h | h
  · exact .inl (apart (by omega))
  · exact .inr (apart (by omega))

theorem barApart_symm {b c : Bar} (h : BarApart b c) : BarApart c b := fun hh => (h hh.symm).symm

theorem place_corner2 (e w : ℕ) (k k' : TK) : place R (e + 1) w (k'.bar 0) = place R e w (k.bar 2) := by
  rw [(corner_bars k').1, (corner_bars k).2.2.1, place, place]
  simp only [Bar.mk.injEq]
  repeat' constructor

theorem place_corner3 (e w : ℕ) (k k' : TK) : place R e (w + 1) (k'.bar 1) = place R e w (k.bar 3) := by
  rw [(corner_bars k').2.1, (corner_bars k).2.2.2, place, place]
  simp only [Bar.mk.injEq]
  repeat' constructor

theorem kindAt_bar_corner (e w : ℕ) (k : TK) :
    place R (e + 1) w ((kindAt R C K (e + 1) w).bar (nameOf 0)) = place R e w (k.bar 2) := place_corner2 _ _ _ _

/-! ### Disjoint bars -/

theorem var_apart {i j : ℕ} (hi : i < count R C) (hj : j < count R C) (hij : i ≠ j) :
    BarApart (barOf R C K i) (barOf R C K j) := by
  obtain ⟨e, w, k, rfl, he, hw, hk⟩ := exists_num hi
  obtain ⟨e', w', k', rfl, he', hw', hk'⟩ := exists_num hj
  rw [barOf_num hw hk, barOf_num hw' hk']
  obtain ⟨n1, n2, n3⟩ := nameOf_lt hk
  obtain ⟨m1, m2, m3⟩ := nameOf_lt hk'
  by_cases s : e = e' ∧ w = w'
  · obtain ⟨rfl, rfl⟩ := s
    have : k ≠ k' := fun h => hij (by rw [h])
    exact place_apart_local (names_apart _ _ n1 _ m1 fun h => this (nameOf_inj h))
  by_cases c2 : e' = e + 1 ∧ w' = w ∧ k' = 0
  · obtain ⟨h1, h2, h3⟩ := c2
    rw [h1, h2, h3, kindAt_bar_corner e w (kindAt R C K e w)]
    exact place_apart_local (names_apart _ _ n1 _ (by omega) n2)
  by_cases c3 : e = e' + 1 ∧ w = w' ∧ k = 0
  · obtain ⟨h1, h2, h3⟩ := c3
    rw [h1, h2, h3, kindAt_bar_corner e' w' (kindAt R C K e' w')]
    exact place_apart_local (names_apart _ _ (by omega) _ m1 (Ne.symm m2))
  refine place_apart (shape_bar _ n1 n2 n3) (shape_bar _ m1 m2 m3) s ?_ ?_
  · rintro ⟨rfl, rfl, h⟩
    exact c2 ⟨rfl, rfl, by have := bar_fst _ _ m1 m2 h; unfold nameOf at this; split at this <;> omega⟩
  · rintro ⟨rfl, rfl, h⟩
    exact c3 ⟨rfl, rfl, by have := bar_fst _ _ n1 n2 h; unfold nameOf at this; split at this <;> omega⟩

theorem con_apart {r r' : (ℕ × ℕ) × LCon} (hr : r ∈ allRecs R C K) (hr' : r' ∈ allRecs R C K) (h : r ≠ r') :
    BarApart (gbar R r) (gbar R r') := by
  obtain ⟨⟨e, w⟩, c⟩ := r
  obtain ⟨⟨e', w'⟩, c'⟩ := r'
  obtain ⟨-, -, hc⟩ := mem_allRecs.1 hr
  obtain ⟨-, -, hc'⟩ := mem_allRecs.1 hr'
  dsimp only at hc hc'
  by_cases s : e = e' ∧ w = w'
  · obtain ⟨rfl, rfl⟩ := s
    exact place_apart_local (cons_apart _ _ hc _ hc' fun h' => h (by rw [h']))
  simp only [gbar]
  have l1 := (cons_ok _ _ hc).2.2.2.2.1
  have l2 := (cons_ok _ _ hc').2.2.2.2.1
  exact place_apart (shape_con hc) (shape_con hc') s (fun h => by have := h.2.2; omega)
    (fun h => by have := h.2.2; omega)

theorem var_con_apart {i : ℕ} (hi : i < count R C) {r : (ℕ × ℕ) × LCon} (hr : r ∈ allRecs R C K) :
    BarApart (barOf R C K i) (gbar R r) := by
  obtain ⟨e', w', k, rfl, he', hw', hk⟩ := exists_num hi
  obtain ⟨⟨e, w⟩, c⟩ := r
  obtain ⟨he, hw, hc⟩ := mem_allRecs.1 hr
  dsimp only at he hw hc
  rw [barOf_num hw' hk]
  obtain ⟨n1, n2, n3⟩ := nameOf_lt hk
  by_cases s : e' = e ∧ w' = w
  · obtain ⟨rfl, rfl⟩ := s
    rw [kindAt_eq he hw]
    exact place_apart_local (names_cons_apart _ _ n1 _ hc)
  by_cases c2 : e' = e + 1 ∧ w' = w ∧ k = 0
  · obtain ⟨h1, h2, h3⟩ := c2
    rw [h1, h2, h3, kindAt_bar_corner e w (K e w)]
    exact place_apart_local (names_cons_apart _ _ (by omega) _ hc)
  have l1 := (cons_ok _ _ hc).2.2.2.2.1
  simp only [gbar]
  refine place_apart (shape_bar _ n1 n2 n3) (shape_con hc) s (fun h => by have := h.2.2; omega) ?_
  rintro ⟨rfl, rfl, h⟩
  exact c2 ⟨rfl, rfl, by have := bar_fst _ _ n1 n2 h; unfold nameOf at this; split at this <;> omega⟩

theorem bars_disjoint : (drawn R C K).bars.Pairwise BarApart := by
  simp only [drawn]
  refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.2 (List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_)
    exact var_apart (List.mem_range.1 hi) (List.mem_range.1 hj) hij
  · exact List.pairwise_map.2 (allRecs_nodup.pairwise_of_forall_ne fun r hr r' hr' h => con_apart hr hr' h)
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    exact var_con_apart (List.mem_range.1 hi) hr

/-! ### Columns -/

theorem col_inj {e w x e' w' x' : ℕ} (hw : w ≤ R) (hw' : w' ≤ R) (hx : 64 ≤ x ∧ x < 128) (hx' : 64 ≤ x' ∧ x' < 128)
    (h : (64 * e + x) * (R + 1) + w = (64 * e' + x') * (R + 1) + w') : e = e' ∧ w = w' ∧ x = x' := by
  have d : ∀ a v, v ≤ R → ((a * (R + 1) + v) / (R + 1) = a ∧ (a * (R + 1) + v) % (R + 1) = v) := by
    intro a v hv
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos R), Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨a1, a2⟩ := d (64 * e + x) w hw
  obtain ⟨b1, b2⟩ := d (64 * e' + x') w' hw'
  rw [h] at a1 a2
  have := a1.symm.trans b1
  have := a2.symm.trans b2
  omega

theorem in_place {e w x : ℕ} {b : ℕ × ℕ × ℕ} (hw : w ≤ R) :
    ((place R e w b).left ≤ (64 * e + x) * (R + 1) + w ∧ (64 * e + x) * (R + 1) + w ≤ (place R e w b).right) ↔
      (b.1 ≤ x ∧ x ≤ b.2.1) := by
  simp only [place]
  rw [(scaled hw).1, (scaled hw).2]
  omega

theorem columns_nodup : ((allRecs R C K).flatMap (gcols R)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun r hr => ?_, allRecs_nodup.pairwise_of_forall_ne fun r hr r' hr' hne => ?_⟩
  · obtain ⟨-, hw, hc⟩ := mem_allRecs.1 hr
    have b := (cons_ok _ _ hc).2.2.2.2.2.2.2.2.2
    exact (cols_nodup' _ _ hc).map_on fun a ha b' hb h => (col_inj hw.le hw.le (b a ha) (b b' hb) h).2.2
  · obtain ⟨⟨e, w⟩, c⟩ := r
    obtain ⟨⟨e', w'⟩, c'⟩ := r'
    obtain ⟨-, hw, hc⟩ := mem_allRecs.1 hr
    obtain ⟨-, hw', hc'⟩ := mem_allRecs.1 hr'
    dsimp only at hw hc hw' hc'
    have b := (cons_ok _ _ hc).2.2.2.2.2.2.2.2.2
    have b' := (cons_ok _ _ hc').2.2.2.2.2.2.2.2.2
    simp only [Function.onFun, gcols, List.disjoint_left, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    obtain ⟨rfl, rfl, rfl⟩ := col_inj hw'.le hw.le (b' x' hx') (b x hx) h
    exact cols_apart _ c hc c' hc' (fun h' => hne (by rw [h'])) x' hx hx'

theorem glob_nameOf {e w k : ℕ} (hk : k < 10) : glob R e w (nameOf k) = num R e w k := by
  unfold nameOf
  split
  · interval_cases k <;> rfl
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rfl

theorem outside_shift {h a b w : ℕ} (H : Outside h a b) : Outside (32 * w + h) (32 * w + a) (32 * w + b) := by
  unfold Outside at *; omega

/-- **The drawing of a grid is a visibility drawing.** -/
theorem dg_isVisibilityDrawing : (dg R C K).IsVisibilityDrawing := by
  refine ⟨?_, ?_, ?_, ?_, ?_, bars_disjoint, columns_nodup, ?_⟩
  · show (system R C K).incidenceGraph.vertices.Nodup
    rw [vertices_eq]; exact List.nodup_range
  · show (drawn R C K).bars.length = (system R C K).incidenceGraph.vertices.length
    simp [drawn, vertices_eq]
  · exact columns_length
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨j, hj, q, hq, he, -⟩ := edge_col hi
    obtain ⟨heC, hwR, hc⟩ := mem_allRecs.1 (List.getElem_mem hj)
    have hq1 : q.1 < 12 := (cons_ok _ _ hc).2.1 q.1 (List.of_mem_zip hq).1
    have := glob_lt heC hwR hq1
    show _ ∈ (system R C K).incidenceGraph.vertices ∧ _ ∈ (system R C K).incidenceGraph.vertices ∧ _
    rw [he, vertices_eq]
    simp only [List.mem_range]
    omega
  · intro b hb
    simp only [drawn, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨i, hi, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨e, w, k, rfl, -, hw, hk⟩ := exists_num (List.mem_range.1 hi)
      rw [barOf_num hw hk]
      have := (bar_le (kindAt R C K e w) _ (nameOf_lt hk).1).1
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)
    · obtain ⟨-, -, hc⟩ := mem_allRecs.1 hr
      have := (cons_ok _ _ hc).2.2.2.2.2.1
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _)
  · intro i hi
    obtain ⟨j, hj, q, hq, he, hx⟩ := edge_col hi
    have hmem := List.getElem_mem hj
    generalize hrj : (allRecs R C K)[j] = r at hq he hx hmem
    obtain ⟨⟨e, w⟩, c⟩ := r
    obtain ⟨heC, hwR, hc⟩ := mem_allRecs.1 hmem
    dsimp only at heC hwR hc he hx hq
    have hq1 : q.1 < 12 := (cons_ok _ _ hc).2.1 q.1 (List.of_mem_zip hq).1
    have hq2 : 64 ≤ q.2 ∧ q.2 < 128 := (cons_ok _ _ hc).2.2.2.2.2.2.2.2.2 q.2 (List.of_mem_zip hq).2
    obtain ⟨v1, v2, v3, v4, v5⟩ := visible _ c hc q hq
    have hb : (dg R C K).bar (glob R e w q.1) = place R e w ((K e w).bar q.1) := by
      rw [bar_var (glob_lt heC hwR hq1), bar_glob heC hwR hq1]
    have hcb : (dg R C K).bar (count R C + j) = place R e w c.2.1 := by rw [bar_con hj, hrj]; rfl
    have hbh := (bar_le (K e w) _ hq1).2
    have hch := (cons_ok _ _ hc).2.2.2.2.2.2.2.2.1
    have he' : (dg R C K).graph.edges[i] = (glob R e w q.1, count R C + j) := he
    have hx' : (dg R C K).columns.getD i 0 = (64 * e + q.2) * (R + 1) + w := hx
    simp only [he', hx']
    rw [hb, hcb]
    refine ⟨(in_place hwR.le).2 v1, (in_place hwR.le).2 v2, by simp only [place]; omega, ?_⟩
    intro v hv hv1 hv2 hl hr
    rw [vertices_eq, List.mem_range] at hv
    show Outside _ _ _
    by_cases hvN : v < count R C
    · rw [bar_var hvN] at hl hr ⊢
      obtain ⟨e', w', k, rfl, he', hw', hk⟩ := exists_num hvN
      rw [barOf_num hw' hk] at hl hr ⊢
      obtain ⟨n1, n2, n3⟩ := nameOf_lt hk
      by_cases s : e' = e ∧ w' = w
      · obtain ⟨rfl, rfl⟩ := s
        rw [kindAt_eq heC hwR] at hl hr ⊢
        have hu : nameOf k ≠ q.1 := by intro h; apply hv1; rw [← h, glob_nameOf hk]
        exact outside_shift (v4 _ n1 hu ((in_place hwR.le).1 ⟨hl, hr⟩).1 ((in_place hwR.le).1 ⟨hl, hr⟩).2)
      by_cases c2 : e' = e + 1 ∧ w' = w ∧ k = 0
      · obtain ⟨h1, h2, h3⟩ := c2
        subst h1 h2 h3
        rw [kindAt_bar_corner e w' (K e w')] at hl hr ⊢
        have hu : (2 : ℕ) ≠ q.1 := by intro h; apply hv1; rw [← h]; rfl
        exact outside_shift (v4 2 (by omega) hu ((in_place hwR.le).1 ⟨hl, hr⟩).1 ((in_place hwR.le).1 ⟨hl, hr⟩).2)
      by_cases c3 : e' = e ∧ w' = w + 1 ∧ k = 1
      · obtain ⟨h1, h2, h3⟩ := c3
        subst h1 h2 h3
        rw [show nameOf 1 = 1 from rfl, place_corner3 e' w (K e' w)] at hl hr ⊢
        have hu : (3 : ℕ) ≠ q.1 := by intro h; apply hv1; rw [← h]; rfl
        exact outside_shift (v4 3 (by omega) hu ((in_place hwR.le).1 ⟨hl, hr⟩).1 ((in_place hwR.le).1 ⟨hl, hr⟩).2)
      refine place_outside (shape_bar _ n1 n2 n3) hq2.1 hq2.2 hwR hbh (by omega) hl hr s ?_ ?_
      · rintro ⟨h1, h2, h3⟩
        exact c2 ⟨h1, h2, by have := bar_fst _ _ n1 n2 h3; unfold nameOf at this; split at this <;> omega⟩
      · rintro ⟨h1, h2, h3⟩
        exact c3 ⟨h1, h2, by have := bar_height _ _ n1 n3 h3; unfold nameOf at this; split at this <;> omega⟩
    · obtain ⟨j', rfl⟩ : ∃ j', v = count R C + j' := ⟨v - count R C, by omega⟩
      have hj' : j' < (allRecs R C K).length := by omega
      rw [bar_con hj'] at hl hr ⊢
      have hjj : j' ≠ j := fun h => hv2 (by rw [h])
      have hne : (allRecs R C K)[j'] ≠ ((e, w), c) := by
        rw [← hrj]; intro h; exact hjj (allRecs_nodup.getElem_inj_iff.1 h)
      have hmem' := List.getElem_mem hj'
      generalize (allRecs R C K)[j'] = r' at hne hmem' hl hr ⊢
      obtain ⟨⟨e', w'⟩, c'⟩ := r'
      obtain ⟨-, -, hc'⟩ := mem_allRecs.1 hmem'
      dsimp only at hc'
      simp only [gbar] at hl hr ⊢
      have l1 := (cons_ok _ _ hc').2.2.2.2.1
      have l2 := (cons_ok _ _ hc').2.2.2.2.2.2.2.1
      by_cases s : e' = e ∧ w' = w
      · obtain ⟨rfl, rfl⟩ := s
        have : c' ≠ c := fun h => hne (by rw [h])
        exact outside_shift (v5 c' hc' this ((in_place hwR.le).1 ⟨hl, hr⟩).1 ((in_place hwR.le).1 ⟨hl, hr⟩).2)
      · exact place_outside (shape_con hc') hq2.1 hq2.2 hwR hbh (by omega) hl hr s
          (fun h => by have := h.2.2; omega) (fun h => by have := h.2.2; omega)

end

end Doors.ETR.StageB
