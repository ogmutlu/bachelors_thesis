import Doors.Tiles.WordOrder

/-!
# The plan of a planar constraint graph

A word of the library gives a coloured plan, and legal directions of its wires are the legal
configurations of the constraint graph.
-/

namespace Doors.Tiles

open Cslib.Complexity Cslib.Complexity.NCL

/-! ### Facts about valid graphs -/

theorem ports_nodup {g : AndOrGraph} (h : g.Valid) : (g.vertices.flatMap Vertex.ports).Nodup := by
  classical
  obtain ⟨hb, -, hw⟩ := h
  have h1 := (ConstraintGraph.wellFormed_iff_filter g.graph).1 hw
  have h2 : g.graph.portMultiset.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro p
    obtain ⟨w, hw⟩ := h1 p.port.edge
    rw [← Multiset.count_filter_of_pos (p := fun q => q.port.edge = p.port.edge) rfl, hw,
      Multiset.count_add, Multiset.count_singleton, Multiset.count_singleton]
    split_ifs with a b
    · rw [a] at b; simp at b
    all_goals simp
  have h3 := h2.map (WeightedPort.map_injective Fin.val_injective)
  rw [g.graph_portMultiset hb] at h3
  exact Multiset.coe_nodup.1 h3

theorem weight_unique {g : AndOrGraph} (h : g.Valid) {v v' : Vertex ℕ} (hv : v ∈ g.vertices)
    (hv' : v' ∈ g.vertices) {p q : WeightedPort ℕ} (hp : p ∈ v.ports) (hq : q ∈ v'.ports)
    (he : p.port.edge = q.port.edge) : p.weight = q.weight := by
  classical
  obtain ⟨hb, -, hw⟩ := h
  have h1 := (ConstraintGraph.wellFormed_iff_filter g.graph).1 hw
  have key {v : Vertex ℕ} (hv : v ∈ g.vertices) {p : WeightedPort ℕ} (hp : p ∈ v.ports) :
      ∃ p' ∈ g.graph.portMultiset, p'.map Fin.val = p := by
    have : p ∈ (↑(g.vertices.flatMap Vertex.ports) : Multiset (WeightedPort ℕ)) :=
      List.mem_flatMap.2 ⟨v, hv, hp⟩
    rw [← g.graph_portMultiset hb] at this
    exact Multiset.mem_map.1 this
  obtain ⟨p', hp', rfl⟩ := key hv hp
  obtain ⟨q', hq', rfl⟩ := key hv' hq
  have he' : p'.port.edge = q'.port.edge := Fin.ext he
  obtain ⟨w, hw⟩ := h1 p'.port.edge
  have aux {r : WeightedPort (Fin g.edgeCount)} (hr : r ∈ g.graph.portMultiset)
      (e : r.port.edge = p'.port.edge) : r.weight = w := by
    have : r ∈ g.graph.portMultiset.filter (fun q => q.port.edge = p'.port.edge) :=
      Multiset.mem_filter.2 ⟨hr, e⟩
    rw [hw, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at this
    rcases this with rfl | rfl <;> rfl
  exact (aux hp' rfl).trans (aux hq' he'.symm).symm

theorem hasAt_unique {g : AndOrGraph} (h : g.Valid) {t t' e : ℕ} {d : Bool}
    (h1 : HasAt g.vertices t e d) (h2 : HasAt g.vertices t' e d) : t = t' := by
  obtain ⟨v, hv, w, hw⟩ := h1
  obtain ⟨v', hv', w', hw'⟩ := h2
  obtain rfl : w = w' :=
    weight_unique h (List.mem_of_getElem? hv) (List.mem_of_getElem? hv') hw hw' rfl
  have hp := (List.nodup_flatMap.1 (ports_nodup h)).2
  rw [List.pairwise_iff_getElem] at hp
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 hv'
  rcases Nat.lt_trichotomy t t' with h | h | h
  · exact absurd hw' (fun hw' => hp t t' a b h hw hw')
  · exact h
  · exact absurd hw' (fun hw' => hp t' t b a h hw' hw)

theorem portVertex_eq {g : AndOrGraph} (h : g.Valid) {t e : ℕ} {d : Bool}
    (h1 : HasAt g.vertices t e d) : g.portVertex e d = t := by
  obtain ⟨v, hv, w, hw⟩ := h1
  unfold AndOrGraph.portVertex
  cases hf : g.vertices.zipIdx.find? (fun v => v.1.ports.any fun p => decide (p.port = ⟨e, d⟩)) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf (v, t) (List.mk_mem_zipIdx_iff_getElem?.2 hv)
    exact this (List.any_eq_true.2 ⟨_, hw, by simp⟩)
  | some x =>
    obtain ⟨v', t'⟩ := x
    have h1 := List.mk_mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hf)
    have hf' := List.find?_some hf
    simp only [List.any_eq_true] at hf'
    obtain ⟨p, hp, hpe⟩ := hf'
    refine hasAt_unique h (e := e) (d := d) ⟨v', h1, p.weight, ?_⟩ ⟨v, hv, w, hw⟩
    rw [← of_decide_eq_true hpe]; exact hp

/-! ### The plan -/

/-- The vertex with the number `t`. -/
def vertexAt (g : AndOrGraph) (t : ℕ) : Vertex ℕ := g.vertices.getD t ⟨[], 0⟩

/-- The blue edges are those of weight two. -/
def blueEdge (g : AndOrGraph) (e : ℕ) : Bool :=
  g.vertices.any fun v => v.ports.any fun p => decide (p.port.edge = e) && decide (p.weight = 2)

/-- All edges of an OR vertex have weight two. -/
def orVertex (g : AndOrGraph) (t : ℕ) : Bool := (vertexAt g t).ports.all fun p => decide (p.weight = 2)

/-- The columns of the edges of a vertex. -/
def vertexCols (g : AndOrGraph) (T : List ℕ) (t : ℕ) : List ℕ :=
  (vertexAt g t).ports.map fun p => T.idxOf p.port.edge

/-- The middle one of these columns. -/
def midCol (g : AndOrGraph) (T : List ℕ) (t : ℕ) : ℕ :=
  ((vertexCols g T t).find? fun x => (vertexCols g T t).any (fun y => decide (y < x)) &&
    (vertexCols g T t).any (fun y => decide (x < y))).getD 0

theorem vertexAt_eq {g : AndOrGraph} {t : ℕ} (ht : t < g.vertices.length) :
    g.vertices[t]? = some (vertexAt g t) := by
  rw [vertexAt, List.getD_eq_getElem _ _ ht, List.getElem?_eq_getElem ht]

theorem hasAt_iff {g : AndOrGraph} {t e : ℕ} {d : Bool} (ht : t < g.vertices.length) :
    HasAt g.vertices t e d ↔ ∃ w, (⟨⟨e, d⟩, w⟩ : WeightedPort ℕ) ∈ (vertexAt g t).ports := by
  unfold HasAt
  rw [vertexAt_eq ht]
  exact ⟨fun ⟨_, h, h'⟩ => Option.some.inj h ▸ h', fun h => ⟨_, rfl, h⟩⟩

theorem vertexAt_mem {g : AndOrGraph} {t : ℕ} (ht : t < g.vertices.length) : vertexAt g t ∈ g.vertices :=
  List.mem_of_getElem? (vertexAt_eq ht)

theorem vertexAt_isAndOr {g : AndOrGraph} (h : g.Valid) {t : ℕ} (ht : t < g.vertices.length) :
    (vertexAt g t).IsAndOr := by
  have := (g.checkVertices_eq_true_iff h.1).2 h.2.1
  exact (Vertex.checkAndOr_eq_true_iff _).1 (List.all_eq_true.1 this _ (vertexAt_mem ht))

theorem idxOf_pairwise {T : List ℕ} (hT : T.Nodup) :
    T.Pairwise fun x y => T.idxOf x < T.idxOf y := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rwa [hT.idxOf_getElem i hi, hT.idxOf_getElem j hj]

theorem blueEdge_iff {g : AndOrGraph} (h : g.Valid) {t : ℕ} (ht : t < g.vertices.length)
    {p : WeightedPort ℕ} (hp : p ∈ (vertexAt g t).ports) :
    blueEdge g p.port.edge = true ↔ p.weight = 2 := by
  simp only [blueEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, q, hq, he, hw⟩
    rw [← hw]; exact weight_unique h (vertexAt_mem ht) hv hp hq he.symm
  · exact fun hw => ⟨_, vertexAt_mem ht, p, hp, rfl, hw⟩

/-- **A word gives a coloured plan.** -/
theorem colouredPlan {w : Word} (h : w.ValidPlane) :
    ColouredPlan w.compile.edgeCount w.compile.vertices.length (w.compile.portVertex · false)
      (w.compile.portVertex · true) (order w).idxOf (midCol w.compile (order w)) (blueEdge w.compile)
      (orVertex w.compile) := by
  obtain ⟨hP, hT, hV, -⟩ := h
  obtain ⟨I, hwires⟩ := orderInv hP hT
  set T := order w
  have eg : (w.run ⟨[], 0, []⟩).verts = w.compile.vertices := rfl
  have em : (w.run ⟨[], 0, []⟩).next = w.compile.edgeCount := rfl
  set g := w.compile
  have hbound := I.bound
  have hcreated := I.created
  have halive := I.alive
  have hbelow := I.below
  have hstar := I.star
  have hmem := I.mem
  have hnd := I.nodup
  rw [hwires] at halive
  rw [em] at hcreated halive hbound hmem
  rw [eg] at hbound hcreated halive hbelow hstar
  simp only [List.not_mem_nil, false_or] at halive
  have src_at {e : ℕ} (he : e < g.edgeCount) : HasAt g.vertices (g.portVertex e false) e false := by
    obtain ⟨t, ht⟩ := hcreated e he
    rwa [portVertex_eq hV ht]
  have dst_at {e : ℕ} (he : e < g.edgeCount) : HasAt g.vertices (g.portVertex e true) e true := by
    obtain ⟨t, ht⟩ := halive e he
    rwa [portVertex_eq hV ht]
  have inc_iff {e t : ℕ} (he : e < g.edgeCount) :
      (g.portVertex e false = t ∨ g.portVertex e true = t) ↔ ∃ d, HasAt g.vertices t e d := by
    constructor
    · rintro (rfl | rfl)
      exacts [⟨_, src_at he⟩, ⟨_, dst_at he⟩]
    · rintro ⟨d, hd⟩
      cases d
      exacts [.inl (portVertex_eq hV hd), .inr (portVertex_eq hV hd)]
  exact {
    lt := fun e he => by
      refine ⟨?_, (dst_at he).lt⟩
      obtain ⟨s, hs, h⟩ := hbelow _ _ (dst_at he)
      change g.portVertex e false < _
      rwa [portVertex_eq hV h]
    inj := fun e he f _ hef => (List.idxOf_inj ((hmem e).2 he)).1 hef
    star := fun t ht => by
      obtain ⟨pre, inc, post, h1, h2, h3, h4⟩ := hstar t ht
      obtain ⟨l, c, r, rfl⟩ := List.length_eq_three.1 h2
      have hin {e : ℕ} (he : e ∈ [l, c, r]) : e < g.edgeCount := by
        obtain ⟨d, hd⟩ := (h3 e).2 he
        exact hbound _ _ _ hd
      have hpw := (idxOf_pairwise hnd).sublist h1
      rw [List.append_assoc, List.pairwise_append, List.pairwise_append] at hpw
      obtain ⟨-, ⟨hinc, -, hpost⟩, hpre⟩ := hpw
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hinc
      have hlc := hinc.1.1
      have hcr := hinc.2.1
      refine ⟨l, c, r, ⟨hin (by simp), hin (by simp), hin (by simp)⟩, ?_, ⟨hlc, hcr⟩, fun e he => ?_,
        fun f hf hs hd => ?_⟩
      · -- the middle column
        have hcols {x : ℕ} : x ∈ vertexCols g T t ↔ x = T.idxOf l ∨ x = T.idxOf c ∨ x = T.idxOf r := by
          have : x ∈ vertexCols g T t ↔ ∃ e ∈ [l, c, r], x = T.idxOf e := by
            rw [vertexCols, List.mem_map]
            constructor
            · rintro ⟨p, hp, rfl⟩
              exact ⟨p.port.edge, (h3 _).1 ⟨p.port.dir, (hasAt_iff ht).2 ⟨p.weight, hp⟩⟩, rfl⟩
            · rintro ⟨e, he, rfl⟩
              obtain ⟨d, hd⟩ := (h3 e).2 he
              obtain ⟨w, hw⟩ := (hasAt_iff ht).1 hd
              exact ⟨_, hw, rfl⟩
          rw [this]; simp
        unfold midCol
        cases hf : (vertexCols g T t).find? (fun x => (vertexCols g T t).any (fun y => decide (y < x)) &&
            (vertexCols g T t).any (fun y => decide (x < y))) with
        | none =>
          exfalso
          refine List.find?_eq_none.1 hf (T.idxOf c) (hcols.2 (.inr (.inl rfl))) ?_
          rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
          exact ⟨⟨_, hcols.2 (.inl rfl), decide_eq_true hlc⟩, _, hcols.2 (.inr (.inr rfl)), decide_eq_true hcr⟩
        | some x =>
          have hx := hcols.1 (List.mem_of_find?_eq_some hf)
          have hp := List.find?_some hf
          rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hp
          obtain ⟨⟨y, hy, hy'⟩, z, hz, hz'⟩ := hp
          have hy := hcols.1 hy
          have hz := hcols.1 hz
          have hy' := of_decide_eq_true hy'
          have hz' := of_decide_eq_true hz'
          rw [Option.getD_some]
          omega
      · rw [inc_iff he, h3 e]; simp
      · have hs' : ∀ s < t, ¬ HasAt g.vertices s f true := fun s hs h => by
          have := portVertex_eq hV h
          omega
        rcases h4 f ⟨_, hs, src_at hf⟩ hs' with h | h | h
        · exact .inl (hpre f h l (by simp))
        · obtain ⟨d, hd'⟩ := (h3 f).2 h
          have := (inc_iff hf).2 ⟨d, hd'⟩
          omega
        · exact .inr (hpost r (by simp) f h)
    blue := fun t ht ho => by
      rcases vertexAt_isAndOr hV ht with ⟨a, b, c, -, hp⟩ | ⟨a, b, c, -, hp⟩
      · have hc : (⟨c, 2⟩ : WeightedPort ℕ) ∈ (vertexAt g t).ports := hp.mem_iff.2 (by simp [Vertex.and])
        have hc' : HasAt g.vertices t c.edge c.dir := (hasAt_iff ht).2 ⟨2, hc⟩
        refine ⟨c.edge, hbound _ _ _ hc', (inc_iff (hbound _ _ _ hc')).2 ⟨_, hc'⟩,
          (blueEdge_iff hV ht hc).2 rfl, fun e he hi hb => ?_⟩
        obtain ⟨d, hd⟩ := (inc_iff he).1 hi
        obtain ⟨u, hu⟩ := (hasAt_iff ht).1 hd
        have hu2 : u = 2 := (blueEdge_iff hV ht hu).1 hb
        have := hp.mem_iff.1 hu
        simp only [Vertex.and, List.mem_cons, List.not_mem_nil, or_false, WeightedPort.mk.injEq] at this
        rcases this with h | h | h
        · omega
        · omega
        · rw [← h.1]
      · exfalso
        have : orVertex g t = true := by
          refine List.all_eq_true.2 fun p hp' => decide_eq_true ?_
          have := hp.mem_iff.1 hp'
          simp only [Vertex.or, List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl | rfl <;> rfl
        rw [ho] at this; exact absurd this (by decide) }

/-! ### Configurations -/

theorem sat_iff_of_isOr {v : Vertex ℕ} (h : v.IsOr) {s : ℕ → Bool} :
    v.Sat s ↔ ∃ p ∈ v.ports, p.port.In s := by
  obtain ⟨a, b, c, hm, hp⟩ := h
  rw [Vertex.sat_iff_of_perm (w := .or a b c) hp hm, Vertex.sat_or]
  simp only [hp.mem_iff, Vertex.or, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left]

theorem sat_iff_of_isAnd {v : Vertex ℕ} (h : v.IsAnd) {s : ℕ → Bool} :
    v.Sat s ↔ ∀ p ∈ v.ports, ∀ q ∈ v.ports, p.weight = 2 → q.weight ≠ 2 → p.port.In s ∨ q.port.In s := by
  obtain ⟨a, b, c, hm, hp⟩ := h
  rw [Vertex.sat_iff_of_perm (w := .and a b c) hp hm, Vertex.sat_and]
  simp only [hp.mem_iff, Vertex.and, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  simp only [OfNat.one_ne_ofNat, false_imp_iff, ne_eq, not_false_iff, true_imp_iff, not_true, and_true,
    true_and]
  tauto

/-- **Legal directions of the wires are legal configurations.** -/
theorem legalDirs_iff_legal {w : Word} (h : w.ValidPlane) {c : Fin w.compile.edgeCount → Bool} :
    LegalDirs (fun e : Fin w.compile.edgeCount => planPath (w.compile.portVertex · false)
        (w.compile.portVertex · true) (order w).idxOf (midCol w.compile (order w)) e)
      (planSegs w.compile.edgeCount (w.compile.portVertex · false) (w.compile.portVertex · true)
        (order w).idxOf (midCol w.compile (order w)) (blueEdge w.compile))
      (planNands w.compile.edgeCount w.compile.vertices.length (w.compile.portVertex · false)
        (w.compile.portVertex · true) (order w).idxOf (midCol w.compile (order w)) (orVertex w.compile)) c ↔
      w.compile.graph.Legal c := by
  have P := colouredPlan h
  have hV := h.2.2.1
  rw [P.legalDirs_iff]
  -- extend the configuration to all numbers
  let s : ℕ → Bool := fun e => if h : e < w.compile.edgeCount then c ⟨e, h⟩ else false
  have hs (e : Fin w.compile.edgeCount) : s e = c e := dite_eq_left e.2
  have hl : w.compile.graph.Legal c ↔ ∀ t < w.compile.vertices.length, (vertexAt w.compile t).Sat s := by
    have e : c = s ∘ Fin.val := funext fun e => (hs e).symm
    conv_lhs => rw [e, ← ConstraintGraph.legal_map, w.compile.graph_map_val hV.1]
    constructor
    · intro h t ht
      have := h ⟨t, ht⟩
      rwa [vertexAt, List.getD_eq_getElem _ _ ht]
    · intro h t
      have := h t t.2
      rwa [vertexAt, List.getD_eq_getElem _ _ t.2] at this
  rw [hl]
  refine forall₂_congr fun t ht => ?_
  -- ports and edges
  have hport {p : WeightedPort ℕ} (hp : p ∈ (vertexAt w.compile t).ports) : ∃ he : p.port.edge < w.compile.edgeCount,
      (w.compile.portVertex p.port.edge false = t ∨ w.compile.portVertex p.port.edge true = t) ∧
        (PointsIn (w.compile.portVertex · false) c t ⟨p.port.edge, he⟩ ↔ p.port.In s) := by
    have he := hV.1 _ (vertexAt_mem ht) p hp
    refine ⟨he, ?_⟩
    have ha : HasAt w.compile.vertices t p.port.edge p.port.dir := (hasAt_iff ht).2 ⟨p.weight, hp⟩
    have hlt : w.compile.portVertex p.port.edge false < w.compile.portVertex p.port.edge true := (P.lt _ he).1
    rw [PointsIn, Port.In, show s p.port.edge = c ⟨_, he⟩ from hs ⟨_, he⟩]
    cases hd : p.port.dir <;> rw [hd] at ha <;> have := portVertex_eq hV ha
    · exact ⟨.inl this, by rw [ite_eq_left this]⟩
    · have hne : ¬ w.compile.portVertex p.port.edge false = t := by omega
      exact ⟨.inr this, by rw [ite_eq_right hne]⟩
  have hedge (e : Fin w.compile.edgeCount) (hi : w.compile.portVertex e false = t ∨ w.compile.portVertex e true = t) :
      ∃ p ∈ (vertexAt w.compile t).ports, p.port.edge = e := by
    obtain ⟨l, m, r, -⟩ := P.star t ht
    -- the ends of an edge are vertices with this edge
    obtain ⟨I, hw⟩ := orderInv h.1 h.2.1
    rcases hi with hi | hi
    · obtain ⟨t', h'⟩ := I.created e e.2
      have h' : HasAt w.compile.vertices t' e false := h'
      obtain rfl : t' = t := (portVertex_eq hV h').symm.trans hi
      obtain ⟨u, hu⟩ := (hasAt_iff ht).1 h'
      exact ⟨_, hu, rfl⟩
    · obtain ⟨t', h'⟩ := (I.alive e e.2).resolve_left (by rw [hw]; simp)
      have h' : HasAt w.compile.vertices t' e true := h'
      obtain rfl : t' = t := (portVertex_eq hV h').symm.trans hi
      obtain ⟨u, hu⟩ := (hasAt_iff ht).1 h'
      exact ⟨_, hu, rfl⟩
  rcases vertexAt_isAndOr hV ht with ha | ha
  · have ho : ¬ orVertex w.compile t = true := by
      obtain ⟨a, b, c, -, hp⟩ := ha
      intro ho
      have := of_decide_eq_true (List.all_eq_true.1 ho ⟨a, 1⟩ (hp.mem_iff.2 (by simp [Vertex.and])))
      simp at this
    rw [ite_eq_right ho, sat_iff_of_isAnd ha]
    constructor
    · intro h p hp q hq hp2 hq2
      obtain ⟨a1, a2, a3⟩ := hport hp
      obtain ⟨b1, b2, b3⟩ := hport hq
      rw [← a3, ← b3]
      refine h _ _ a2 b2 ((blueEdge_iff hV ht hp).2 hp2) ?_
      rw [← Bool.not_eq_true, blueEdge_iff hV ht hq]; exact hq2
    · intro h e f he hf hb hr
      obtain ⟨p, hp, hpe⟩ := hedge e he
      obtain ⟨q, hq, hqe⟩ := hedge f hf
      obtain ⟨a1, -, a3⟩ := hport hp
      obtain ⟨b1, -, b3⟩ := hport hq
      have e1 : (⟨p.port.edge, a1⟩ : Fin w.compile.edgeCount) = e := Fin.ext hpe
      have e2 : (⟨q.port.edge, b1⟩ : Fin w.compile.edgeCount) = f := Fin.ext hqe
      rw [← e1, ← e2, a3, b3]
      rw [← hpe] at hb
      rw [← hqe] at hr
      refine h p hp q hq ((blueEdge_iff hV ht hp).1 hb) fun h2 => ?_
      rw [(blueEdge_iff hV ht hq).2 h2] at hr; exact absurd hr (by decide)
  · have ho : orVertex w.compile t = true := by
      obtain ⟨a, b, c, -, hp⟩ := ha
      refine List.all_eq_true.2 fun p hp' => decide_eq_true ?_
      have := hp.mem_iff.1 hp'
      simp only [Vertex.or, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> rfl
    rw [ite_eq_left ho, sat_iff_of_isOr ha]
    constructor
    · rintro ⟨e, he, h⟩
      obtain ⟨p, hp, hpe⟩ := hedge e he
      obtain ⟨a1, -, a3⟩ := hport hp
      have e1 : (⟨p.port.edge, a1⟩ : Fin w.compile.edgeCount) = e := Fin.ext hpe
      exact ⟨p, hp, a3.1 (e1 ▸ h)⟩
    · rintro ⟨p, hp, h⟩
      obtain ⟨a1, a2, a3⟩ := hport hp
      exact ⟨_, a2, a3.2 h⟩

end Doors.Tiles
