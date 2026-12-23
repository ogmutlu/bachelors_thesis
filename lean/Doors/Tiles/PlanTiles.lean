import Doors.Tiles.Plan

/-!
# The tiles of a constraint graph

A plan of a graph, together with the colours of its edges (`sgn e = true` for blue) and the list of the
OR vertices, gives tiles of Chapter 4. The directions of the wires allow a legal placement if and only
if every vertex of the constraint graph is satisfied.
-/

namespace Doors.Tiles

/-- The segments of all wires. -/
def planSegs (m : ℕ) (src dst col mid : ℕ → ℕ) (sgn : ℕ → Bool) : List Seg :=
  (List.range m).flatMap fun e => (planPath src dst col mid e).consecutivePairs.map fun x => (x, sgn e)

/-- The OR vertices and the insides of the wires. -/
def planNands (m n : ℕ) (src dst col mid : ℕ → ℕ) (isOr : ℕ → Bool) : List (ℕ × ℕ) :=
  ((List.range n).filter isOr).map (fun t => (mid t, 2 * t)) ++
    (List.range m).flatMap fun e => (planPath src dst col mid e).tail.dropLast

/-- All tiles with doors. -/
def planTiles (m : ℕ) (src dst col mid : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap (planPath src dst col mid)

/-- The edge `e` points into the vertex `t`, where `c e = true` means that it points to `dst e`. -/
def PointsIn {m : ℕ} (src : ℕ → ℕ) (c : Fin m → Bool) (t : ℕ) (e : Fin m) : Prop :=
  if src e = t then c e = false else c e = true

/-- A plan with colours: every AND vertex has exactly one blue edge. -/
structure ColouredPlan (m n : ℕ) (src dst col mid : ℕ → ℕ) (sgn isOr : ℕ → Bool) : Prop
    extends Plan m n src dst col mid where
  blue : ∀ t < n, isOr t = false → ∃ b < m, (src b = t ∨ dst b = t) ∧ sgn b = true ∧
    ∀ e < m, (src e = t ∨ dst e = t) → sgn e = true → e = b

theorem Four.ext_get {f g : Four} (h : ∀ s, f.get s = g.get s) : f = g := by
  obtain ⟨a, b, c, d⟩ := f
  obtain ⟨a', b', c', d'⟩ := g
  have h1 := h .left; have h2 := h .right; have h3 := h .bottom; have h4 := h .top
  simp only [Four.get] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- The sides of a vertex with edges of the colour `b`. The colours of the left, middle and right edge
are `sl`, `sc` and `sr`, and `up` says whether the middle edge goes up. -/
def vertexSides (up sl sc sr b : Bool) : Four := (sl == b, sr == b, !up && (sc == b), up && (sc == b))

theorem good_wire : ∀ s t : Side, s ≠ t →
    motionGood (true, Four.of fun r => decide (r = s) || decide (r = t), (false, false, false, false)) = true := by
  have : ∀ s ∈ sides, ∀ t ∈ sides, s ≠ t → motionGood
      (true, Four.of fun r => decide (r = s) || decide (r = t), (false, false, false, false)) = true := by
    decide +kernel
  exact fun s t => this s (mem_sides s) t (mem_sides t)

theorem good_or : ∀ up sl sc sr : Bool, motionGood (true, (vertexSides up sl sc sr true).or
    (vertexSides up sl sc sr false), (false, false, false, false)) = true := by decide +kernel

theorem good_and : ∀ up sl sc sr : Bool, ((sl && !sc && !sr) || (!sl && sc && !sr) || (!sl && !sc && sr)) = true →
    motionGood (false, vertexSides up sl sc sr true, vertexSides up sl sc sr false) = true := by
  decide +kernel

theorem good_empty : motionGood .empty = true := by decide +kernel

namespace ColouredPlan

variable {m n : ℕ} {src dst col mid : ℕ → ℕ} {sgn isOr : ℕ → Bool}
  (P : ColouredPlan m n src dst col mid sgn isOr)
include P

local notation "segsP" => planSegs m src dst col mid sgn
local notation "nandsP" => planNands m n src dst col mid isOr
local notation "tilesP" => planTiles m src dst col mid
local notation "pathP" => fun e : Fin m => planPath src dst col mid e

omit P in
theorem mem_segs {x y : ℕ × ℕ} {b : Bool} :
    ((x, y), b) ∈ segsP ↔ ∃ e < m, sgn e = b ∧ Adj (planPath src dst col mid e) x y := by
  simp only [planSegs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, adj_iff]
  constructor
  · rintro ⟨e, he, p, hp, rfl, rfl⟩; exact ⟨e, he, rfl, hp⟩
  · rintro ⟨e, he, rfl, hp⟩; exact ⟨e, he, _, hp, rfl, rfl⟩

omit P in
theorem mem_nands {x : ℕ × ℕ} :
    x ∈ nandsP ↔ (∃ t < n, isOr t = true ∧ x = (mid t, 2 * t)) ∨ Inside pathP x := by
  rw [planNands, List.mem_append]
  refine or_congr ?_ ?_
  · simp only [List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨t, ⟨h1, h2⟩, h3⟩ => ⟨t, h1, h2, h3.symm⟩, fun ⟨t, h1, h2, h3⟩ => ⟨t, ⟨h1, h2⟩, h3.symm⟩⟩
  · simp only [List.mem_flatMap, List.mem_range, mem_inside_iff]
    exact ⟨fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩, fun ⟨e, h⟩ => ⟨e, e.2, h⟩⟩

omit P in
theorem ports_iff {x : ℕ × ℕ} {s : Side} :
    (tileKey segsP nandsP x).ports s = true ↔ HasPort pathP x s := by
  rw [tileKey_ports]
  simp only [mem_segs, HasPort]
  constructor
  · rintro ⟨q, b, h, ⟨e, he, -, h'⟩ | ⟨e, he, -, h'⟩⟩
    exacts [⟨⟨e, he⟩, q, h, .inl h'⟩, ⟨⟨e, he⟩, q, h, .inr h'⟩]
  · rintro ⟨e, q, h, h' | h'⟩
    exacts [⟨q, _, h, .inl ⟨e, e.2, rfl, h'⟩⟩, ⟨q, _, h, .inr ⟨e, e.2, rfl, h'⟩⟩]

/-- The segments at a vertex. -/
theorem signSides_vertex {t : ℕ} (ht : t < n) {b : Bool} {s : Side} :
    (signSides segsP b (mid t, 2 * t)).get s = true ↔ ∃ e < m, (src e = t ∨ dst e = t) ∧ sgn e = b ∧
      s = sideAt (mid t) (col e) (decide (src e = t)) := by
  rw [signSides_get]
  simp only [mem_segs]
  constructor
  · rintro ⟨y, h, ⟨e, he, hb, h'⟩ | ⟨e, he, hb, h'⟩⟩
    · obtain ⟨h1, h2⟩ := P.adj_up he ht h'
      exact ⟨e, he, .inl h1, hb, by rw [decide_eq_true h1]; exact h.side_unique h2⟩
    · obtain ⟨h1, h2⟩ := P.adj_down he ht h'
      have : src e ≠ t := by have := (P.lt e he).1; omega
      exact ⟨e, he, .inr h1, hb, by rw [decide_eq_false this]; exact h.side_unique h2⟩
  · rintro ⟨e, he, h, hb, rfl⟩
    by_cases h1 : src e = t
    · subst h1
      obtain ⟨y, hy⟩ := P.exists_adj_up he
      exact ⟨y, by rw [decide_eq_true rfl]; exact (P.adj_up he ht hy).2, .inl ⟨e, he, hb, hy⟩⟩
    · obtain rfl := h.resolve_left h1
      obtain ⟨y, hy⟩ := P.exists_adj_down he
      exact ⟨y, by rw [decide_eq_false h1]; exact (P.adj_down he ht hy).2, .inr ⟨e, he, hb, hy⟩⟩

theorem signSides_eq {t : ℕ} (ht : t < n) : ∃ (up : Bool) (l c r : ℕ), (l < m ∧ c < m ∧ r < m) ∧
    (l ≠ c ∧ l ≠ r ∧ c ≠ r) ∧ (∀ e < m, (src e = t ∨ dst e = t) ↔ (e = l ∨ e = c ∨ e = r)) ∧
    ∀ b, signSides segsP b (mid t, 2 * t) = vertexSides up (sgn l) (sgn c) (sgn r) b := by
  obtain ⟨l, c, r, hm, h1, h2, h3, -⟩ := P.star t ht
  refine ⟨decide (src c = t), l, c, r, hm, ?_, h3, fun b => Four.ext_get fun s => ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> omega
  · rw [Bool.eq_iff_iff, P.signSides_vertex ht]
    have sl (u : Bool) : sideAt (mid t) (col l) u = .left := by
      unfold sideAt; rw [ite_eq_left (by omega)]
    have sr (u : Bool) : sideAt (mid t) (col r) u = .right := by
      unfold sideAt; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have sc (u : Bool) : sideAt (mid t) (col c) u = if u then .top else .bottom := by
      unfold sideAt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have key : (∃ e < m, (src e = t ∨ dst e = t) ∧ sgn e = b ∧
        s = sideAt (mid t) (col e) (decide (src e = t))) ↔ (sgn l = b ∧ s = .left) ∨
          (sgn c = b ∧ s = if decide (src c = t) then .top else .bottom) ∨ (sgn r = b ∧ s = .right) := by
      constructor
      · rintro ⟨e, he, hi, hb, rfl⟩
        rcases (h3 e he).1 hi with rfl | rfl | rfl
        exacts [.inl ⟨hb, sl _⟩, .inr (.inl ⟨hb, sc _⟩), .inr (.inr ⟨hb, sr _⟩)]
      · rintro (⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, rfl⟩)
        exacts [⟨l, hm.1, (h3 l hm.1).2 (.inl rfl), hb, (sl _).symm⟩,
          ⟨c, hm.2.1, (h3 c hm.2.1).2 (.inr (.inl rfl)), hb, (sc _).symm⟩,
          ⟨r, hm.2.2, (h3 r hm.2.2).2 (.inr (.inr rfl)), hb, (sr _).symm⟩]
    rw [key]
    cases decide (src c = t) <;> cases s <;> simp [vertexSides, Four.get]

theorem vertex_nand {t : ℕ} (ht : t < n) : (mid t, 2 * t) ∈ nandsP ↔ isOr t = true := by
  rw [mem_nands]
  constructor
  · rintro (⟨t', -, h, e⟩ | h)
    · have := congrArg Prod.snd e
      obtain rfl : t = t' := by simp only at this; omega
      exact h
    · exact absurd h (P.not_inside ht)
  · exact fun h => .inl ⟨t, ht, h, rfl⟩

theorem segsOK : SegsOK motionTiles.toTileSet segsP nandsP tilesP where
  small x := by
    change motionGood _ = true
    by_cases hin : Inside pathP x
    · have hN : x ∈ nandsP := mem_nands.2 (.inr hin)
      obtain ⟨i, j, hj, h0, h1⟩ := hin
      obtain ⟨s, t, _, _, hst, -, -, -, -, hports⟩ := P.wires.inside_ports hj h0 h1
      convert good_wire s t hst using 1
      rw [tileKey, ite_eq_left hN]
      refine congrArg (fun f : Four => motionGood (true, f, (false, false, false, false)))
        (Four.ext_get fun r => ?_)
      have h := ports_iff (n := n) (src := src) (dst := dst) (col := col) (mid := mid) (m := m)
        (isOr := isOr) (sgn := sgn) (x := x) (s := r)
      have h0 : Four.get (false, false, false, false) r = false := by cases r <;> rfl
      rw [tileKey, ite_eq_left hN, Key.ports, h0, Bool.or_false] at h
      rw [Bool.eq_iff_iff, h, hports r]
      simp
    · by_cases hx : ∃ t < n, x = (mid t, 2 * t)
      · obtain ⟨t, ht, rfl⟩ := hx
        obtain ⟨up, l, c, r, hm, hne, hinc, hs⟩ := P.signSides_eq ht
        rw [tileKey, hs, hs]
        by_cases ho : isOr t = true
        · rw [ite_eq_left ((P.vertex_nand ht).2 ho)]; exact good_or _ _ _ _
        · rw [ite_eq_right (fun h => ho ((P.vertex_nand ht).1 h))]
          refine good_and _ _ _ _ ?_
          obtain ⟨b, hb, h1, h2, h3⟩ := P.blue t ht (by simpa using ho)
          have a1 := h3 l hm.1 ((hinc l hm.1).2 (.inl rfl))
          have a2 := h3 c hm.2.1 ((hinc c hm.2.1).2 (.inr (.inl rfl)))
          have a3 := h3 r hm.2.2 ((hinc r hm.2.2).2 (.inr (.inr rfl)))
          have n1 {e : ℕ} (h : e ≠ b) (h' : sgn e = true → e = b) : sgn e = false := by
            by_contra hc; exact h (h' (by simpa using hc))
          rcases (hinc b hb).1 h1 with rfl | rfl | rfl
          · simp [h2, n1 hne.1.symm a2, n1 hne.2.1.symm a3]
          · simp [h2, n1 hne.1 a1, n1 hne.2.2.symm a3]
          · simp [h2, n1 hne.2.1 a1, n1 hne.2.2 a2]
      · -- no doors
        have hno (s : Side) : ¬ HasPort pathP x s := by
          rintro ⟨e, y, -, h⟩
          exact hx (P.end_cases e.2 (h.elim (fun h => h.mem.1) fun h => h.mem.2) hin)
        have hN : x ∉ nandsP := by
          rw [mem_nands]
          rintro (⟨t, ht, -, h⟩ | h)
          exacts [hx ⟨t, ht, h⟩, hin h]
        have h0 (b : Bool) : signSides segsP b x = (false, false, false, false) := by
          refine Four.ext_get fun s => ?_
          have h0 : Four.get (false, false, false, false) s = false := by cases s <;> rfl
          rw [h0, ← Bool.not_eq_true]
          intro h
          refine hno s (ports_iff (n := n) (isOr := isOr) (sgn := sgn).1 ?_)
          rw [tileKey, ite_eq_right hN, Key.ports, Bool.or_eq_true]
          cases b
          exacts [.inr h, .inl h]
        rw [tileKey, ite_eq_right hN, h0, h0]
        exact good_empty
  next e he := by
    obtain ⟨⟨x, y⟩, b⟩ := e
    obtain ⟨e, he, -, h⟩ := mem_segs.1 he
    exact P.wires.unit ⟨e, he⟩ _ _ h
  mem e he := by
    obtain ⟨⟨x, y⟩, b⟩ := e
    obtain ⟨e, he, -, h⟩ := mem_segs.1 he
    exact ⟨List.mem_flatMap.2 ⟨e, List.mem_range.2 he, h.mem.1⟩,
      List.mem_flatMap.2 ⟨e, List.mem_range.2 he, h.mem.2⟩⟩
  sub x hx := by
    rcases mem_nands.1 hx with ⟨t, ht, -, rfl⟩ | ⟨e, j, h, -, -⟩
    · obtain ⟨l, c, r, hm, -, -, h3, -⟩ := P.star t ht
      have key {e : ℕ} (he : e < m) (h : src e = t ∨ dst e = t) : (mid t, 2 * t) ∈ tilesP := by
        rcases h with rfl | rfl
        · obtain ⟨y, hy⟩ := P.exists_adj_up he
          exact List.mem_flatMap.2 ⟨e, List.mem_range.2 he, hy.mem.1⟩
        · obtain ⟨y, hy⟩ := P.exists_adj_down he
          exact List.mem_flatMap.2 ⟨e, List.mem_range.2 he, hy.mem.2⟩
      exact key hm.1 ((h3 l hm.1).2 (.inl rfl))
    · exact List.mem_flatMap.2 ⟨e, List.mem_range.2 e.2, List.mem_of_getElem? h⟩

/-- The wires of a plan are wires of tiles. -/
theorem wireTiles : WireTiles motionTiles pathP segsP nandsP tilesP where
  toWires := P.wires
  ok := P.segsOK
  ports _ _ := ports_iff
  inside _ hx := mem_nands.2 (.inr hx)

/-- The door of an edge at a vertex opens into its tile if and only if the edge points away. -/
theorem cut_vertex {t : ℕ} (ht : t < n) {c : Fin m → Bool} {e : Fin m} (h : src e = t ∨ dst e = t) :
    cut pathP (full pathP c) (mid t, 2 * t) (sideAt (mid t) (col e) (decide (src e = t))) = true ↔
      ¬ PointsIn src c t e := by
  by_cases h1 : src e = t
  · subst h1
    obtain ⟨y, hy⟩ := P.exists_adj_up e.2
    have hn := (P.adj_up e.2 ht hy).2
    obtain ⟨j, a, b⟩ := hy
    have hj := idx_lt b
    rw [decide_eq_true rfl, P.wireTiles.cut_first (i := e) a b hn, PointsIn, ite_eq_left rfl, full]
    cases c e <;> simp <;> omega
  · obtain rfl := h.resolve_left h1
    obtain ⟨y, hy⟩ := P.exists_adj_down e.2
    have hn := (P.adj_down e.2 ht hy).2
    obtain ⟨j, a, b⟩ := hy
    have hj := idx_lt b
    rw [decide_eq_false h1, P.wireTiles.cut_last (i := e) a b hn, PointsIn, ite_eq_right h1, full]
    cases c e <;> simp <;> omega

/-- **Legal directions of the wires are configurations that satisfy every vertex.** -/
theorem legalDirs_iff {c : Fin m → Bool} : LegalDirs pathP segsP nandsP c ↔
    ∀ t < n, if isOr t then ∃ e : Fin m, (src e = t ∨ dst e = t) ∧ PointsIn src c t e
      else ∀ e f : Fin m, (src e = t ∨ dst e = t) → (src f = t ∨ dst f = t) → sgn e = true →
        sgn f = false → PointsIn src c t e ∨ PointsIn src c t f := by
  have W := P.wireTiles
  have hv (t : ℕ) (ht : t < n) :
      (tileKey segsP nandsP (mid t, 2 * t)).allowed (cut pathP (full pathP c) (mid t, 2 * t)) = true ↔
        if isOr t then ∃ e : Fin m, (src e = t ∨ dst e = t) ∧ PointsIn src c t e
          else ∀ e f : Fin m, (src e = t ∨ dst e = t) → (src f = t ∨ dst f = t) → sgn e = true →
            sgn f = false → PointsIn src c t e ∨ PointsIn src c t f := by
    by_cases ho : isOr t = true
    · have hN := (P.vertex_nand ht).2 ho
      rw [ite_eq_left ho, allowed_nand hN]
      constructor
      · rintro ⟨s, h1, h2⟩
        rw [tileKey_ports] at h1
        obtain ⟨q, b, h1⟩ := h1
        obtain ⟨e, he, h3, -, rfl⟩ := (P.signSides_vertex ht).1 (signSides_get.2 ⟨q, h1⟩)
        refine ⟨⟨e, he⟩, h3, ?_⟩
        by_contra hc
        rw [(P.cut_vertex ht (e := ⟨e, he⟩) h3).2 hc] at h2
        exact absurd h2 (by decide)
      · rintro ⟨e, he, h⟩
        refine ⟨sideAt (mid t) (col e) (decide (src e = t)), ?_, ?_⟩
        · obtain ⟨q, hq⟩ := signSides_get.1 ((P.signSides_vertex ht).2 ⟨e, e.2, he, rfl, rfl⟩)
          exact tileKey_ports.2 ⟨q, _, hq⟩
        · rw [← Bool.not_eq_true, P.cut_vertex ht he, not_not]; exact h
    · have hN : (mid t, 2 * t) ∉ nandsP := fun h => ho ((P.vertex_nand ht).1 h)
      rw [ite_eq_right ho, allowed_split hN]
      constructor
      · intro h e f he hf hse hsf
        by_contra hc
        push Not at hc
        exact h ⟨⟨_, (P.signSides_vertex ht).2 ⟨e, e.2, he, hse, rfl⟩, (P.cut_vertex ht he).2 hc.1⟩,
          _, (P.signSides_vertex ht).2 ⟨f, f.2, hf, hsf, rfl⟩, (P.cut_vertex ht hf).2 hc.2⟩
      · rintro h ⟨⟨s, h1, h2⟩, s', h3, h4⟩
        obtain ⟨e, he, a1, a2, rfl⟩ := (P.signSides_vertex ht).1 h1
        obtain ⟨f, hf, b1, b2, rfl⟩ := (P.signSides_vertex ht).1 h3
        exact (h ⟨e, he⟩ ⟨f, hf⟩ a1 b1 a2 b2).elim ((P.cut_vertex ht (e := ⟨e, he⟩) a1).1 h2)
          ((P.cut_vertex ht (e := ⟨f, hf⟩) b1).1 h4)
  constructor
  · exact fun h t ht => (hv t ht).1 (h _ (P.not_inside ht))
  · intro h x hx
    by_cases hx' : ∃ t < n, x = (mid t, 2 * t)
    · obtain ⟨t, ht, rfl⟩ := hx'
      exact (hv t ht).2 (h t ht)
    · have hN : x ∉ nandsP := by
        rw [mem_nands]
        rintro (⟨t, ht, -, h⟩ | h)
        exacts [hx' ⟨t, ht, h⟩, hx h]
      rw [allowed_split hN]
      rintro ⟨⟨s, h1, -⟩, -⟩
      obtain ⟨q, -, h1⟩ := signSides_get.1 h1
      have : x ∈ tilesP := h1.elim (fun h => (P.segsOK.mem _ h).1) fun h => (P.segsOK.mem _ h).2
      obtain ⟨e, he, h2⟩ := List.mem_flatMap.1 this
      exact hx' (P.end_cases (List.mem_range.1 he) h2 hx)

end ColouredPlan

end Doors.Tiles
