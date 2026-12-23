import Doors.Tiles.Build

/-!
# From a planar drawing to doors

The routes of a planar orthogonal drawing of the incidence graph of a formula, refined to unit steps,
are wires of tiles. So the doors built from them can be placed legally if and only if the formula is
satisfiable.
-/

namespace Doors.Tiles

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.Orthogonal

/-- The tile at a grid point. -/
def toTile (p : Point) : ℕ × ℕ := (p.1.toNat, p.2.toNat)

/-- The segments of all wires. -/
def segs (φ : CNF ℕ) (d : Graph.OrthogonalDrawing) : List Seg :=
  (d.routes.zip (occurrences φ)).flatMap fun x =>
    (x.1.map toTile).consecutivePairs.map fun e => (e, x.2.lit.2)

/-- The tiles in which some door has to open outwards: the clauses and the insides of the wires. -/
def nands (φ : CNF ℕ) (d : Graph.OrthogonalDrawing) : List (ℕ × ℕ) :=
  (d.positions.drop φ.distinctVars.length).map toTile ++
    d.routes.flatMap fun r => (r.map toTile).tail.dropLast

/-- All tiles that may have doors. -/
def tiles (d : Graph.OrthogonalDrawing) : List (ℕ × ℕ) :=
  d.positions.map toTile ++ d.routes.flatMap fun r => r.map toTile

/-! ### Lists -/

theorem adj_iff {l : List (ℕ × ℕ)} {x y : ℕ × ℕ} : Adj l x y ↔ (x, y) ∈ l.consecutivePairs := by
  rw [List.mem_consecutivePairs_iff_exists_getElem]
  constructor
  · rintro ⟨j, h1, h2⟩
    obtain ⟨a, b⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨c, d⟩ := List.getElem?_eq_some_iff.1 h2
    exact ⟨j, c, b, d⟩
  · rintro ⟨j, h, h1, h2⟩
    exact ⟨j, List.getElem?_eq_some_iff.2 ⟨_, h1⟩, List.getElem?_eq_some_iff.2 ⟨_, h2⟩⟩

theorem adj_reverse {l : List (ℕ × ℕ)} {x y : ℕ × ℕ} : Adj l.reverse x y ↔ Adj l y x := by
  have key {l : List (ℕ × ℕ)} {x y : ℕ × ℕ} (h : Adj l y x) : Adj l.reverse x y := by
    obtain ⟨j, h1, h2⟩ := h
    have hj := idx_lt h2
    refine ⟨l.length - 1 - (j + 1), ?_, ?_⟩
    · rw [List.getElem?_reverse (by omega), ← h2]; congr 1; omega
    · rw [List.getElem?_reverse (by omega), ← h1]; congr 1; omega
  exact ⟨fun h => by simpa using key h, key⟩

theorem mem_inside_iff {l : List (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ l.tail.dropLast ↔ ∃ j, l[j]? = some x ∧ 0 < j ∧ j + 1 < l.length := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, h⟩
    have hj : j < l.tail.dropLast.length := (List.getElem?_eq_some_iff.1 h).1
    simp only [List.length_dropLast, List.length_tail] at hj
    rw [List.getElem?_dropLast, ite_eq_left (by simp only [List.length_tail]; omega),
      List.getElem?_tail] at h
    exact ⟨j + 1, h, by omega, by omega⟩
  · rintro ⟨j, h, h0, h1⟩
    refine ⟨j - 1, ?_⟩
    rw [List.getElem?_dropLast, ite_eq_left (by simp only [List.length_tail]; omega),
      List.getElem?_tail, ← h]
    congr 1; omega

theorem inside_reverse {l : List (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ l.reverse.tail.dropLast ↔ x ∈ l.tail.dropLast := by
  rw [List.tail_reverse, List.dropLast_reverse, List.mem_reverse, List.tail_dropLast]

theorem four_le_count {α β : Type} [DecidableEq β] (l : List α) (f : α → β) (b : β)
    (g : Side → Fin l.length) (hg : Function.Injective g) (h : ∀ s, f l[g s] = b) :
    4 ≤ (l.map f).count b := by
  have e : l.map f = (List.finRange l.length).map fun i => f l[i] := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  rw [e, List.count, List.countP_map, List.countP_eq_length_filter]
  calc 4 = (Finset.univ.image g).card := by
        rw [Finset.card_image_of_injective _ hg]; rfl
    _ ≤ ((List.finRange l.length).filter ((fun x => x == b) ∘ fun i => f l[i])).toFinset.card := by
        refine Finset.card_le_card fun i hi => ?_
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hi
        simpa using h s
    _ ≤ _ := List.toFinset_card_le _

/-! ### The drawing -/

/-- A planar drawing of the incidence graph in unit steps, with nonnegative coordinates. -/
structure UnitDrawing (φ : CNF ℕ) (d : Graph.OrthogonalDrawing) : Prop where
  planar : (SAT.incidenceGraph φ).IsPlanarOrthogonalDrawing d
  unit : ∀ i < (occurrences φ).length, ∀ e ∈ (d.routes.getD i []).consecutivePairs,
    length e.1 e.2 = 1
  long : ∀ i < (occurrences φ).length, 3 ≤ (d.routes.getD i []).length
  pos_positions : ∀ p ∈ d.positions, 0 ≤ p.1 ∧ 0 ≤ p.2
  pos_routes : ∀ r ∈ d.routes, ∀ p ∈ r, 0 ≤ p.1 ∧ 0 ≤ p.2

theorem toTile_inj {p q : Point} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (hq : 0 ≤ q.1 ∧ 0 ≤ q.2)
    (h : toTile p = toTile q) : p = q := by
  simp only [toTile, Prod.mk.injEq] at h
  ext <;> omega

theorem toTile_next {p q : Point} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (hq : 0 ≤ q.1 ∧ 0 ≤ q.2)
    (h : length p q = 1) : ∃ s, Next (toTile p) s (toTile q) := by
  unfold length at h
  have : (p.1 = q.1 + 1 ∧ p.2 = q.2) ∨ (q.1 = p.1 + 1 ∧ p.2 = q.2) ∨
      (p.2 = q.2 + 1 ∧ p.1 = q.1) ∨ (q.2 = p.2 + 1 ∧ p.1 = q.1) := by omega
  rcases this with h | h | h | h
  · exact ⟨.left, by simp only [Next, toTile]; omega⟩
  · exact ⟨.right, by simp only [Next, toTile]; omega⟩
  · exact ⟨.bottom, by simp only [Next, toTile]; omega⟩
  · exact ⟨.top, by simp only [Next, toTile]; omega⟩

namespace UnitDrawing

variable {φ : CNF ℕ} {d : Graph.OrthogonalDrawing}

/-- The position of a variable. -/
def varPos (φ : CNF ℕ) (d : Graph.OrthogonalDrawing) (v : ℕ) : Point :=
  (SAT.incidenceGraph φ).drawingPosition d (φ.distinctVars.idxOf v)

/-- The position of a clause. -/
def clausePos (φ : CNF ℕ) (d : Graph.OrthogonalDrawing) (c : ℕ) : Point :=
  (SAT.incidenceGraph φ).drawingPosition d (φ.distinctVars.length + c)

/-- The tiles of a route. -/
def line (d : Graph.OrthogonalDrawing) (i : ℕ) : List (ℕ × ℕ) := (d.routes.getD i []).map toTile

open Classical in
/-- The tiles of a route, from the variable to the clause. -/
noncomputable def path (φ : CNF ℕ) (d : Graph.OrthogonalDrawing) (i : Fin (occurrences φ).length) :
    List (ℕ × ℕ) :=
  if (d.routes.getD i []).head? = some (varPos φ d (occurrences φ)[i].lit.1) then line d i
  else (line d i).reverse

theorem path_eq (φ : CNF ℕ) (d : Graph.OrthogonalDrawing) (i : Fin (occurrences φ).length) :
    path φ d i = line d i ∨ path φ d i = (line d i).reverse := by
  unfold path; split <;> simp

theorem mem_path {i : Fin (occurrences φ).length} {x : ℕ × ℕ} : x ∈ path φ d i ↔ x ∈ line d i := by
  rcases path_eq φ d i with h | h <;> simp [h]

theorem path_length {i : Fin (occurrences φ).length} : (path φ d i).length = (line d i).length := by
  rcases path_eq φ d i with h | h <;> simp [h]

theorem adj_path {i : Fin (occurrences φ).length} {x y : ℕ × ℕ} :
    (Adj (path φ d i) x y ∨ Adj (path φ d i) y x) ↔
      (x, y) ∈ (line d i).consecutivePairs ∨ (y, x) ∈ (line d i).consecutivePairs := by
  rw [← adj_iff, ← adj_iff]
  rcases path_eq φ d i with h | h
  · rw [h]
  · rw [h, adj_reverse, adj_reverse, or_comm]

variable (D : UnitDrawing φ d)
include D

theorem routes_length : d.routes.length = (occurrences φ).length := by
  rw [D.planar.edgeCount]; simp [SAT.incidenceGraph]

theorem positions_length : d.positions.length = φ.distinctVars.length + φ.length := by
  rw [D.planar.vertexCount]; simp [SAT.incidenceGraph]

theorem route_mem (i : Fin (occurrences φ).length) : d.routes.getD i [] ∈ d.routes := by
  have : (i : ℕ) < d.routes.length := by rw [D.routes_length]; exact i.2
  rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem _

theorem route_nonneg {i : Fin (occurrences φ).length} {p : Point} (hp : p ∈ d.routes.getD i []) :
    0 ≤ p.1 ∧ 0 ≤ p.2 := D.pos_routes _ (D.route_mem i) _ hp

omit D in
theorem edge_lt (i : Fin (occurrences φ).length) : (i : ℕ) < (SAT.incidenceGraph φ).edges.length := by
  simp [SAT.incidenceGraph]

omit D in
theorem edge_eq (i : Fin (occurrences φ).length) :
    (SAT.incidenceGraph φ).edges[(i : ℕ)]'(edge_lt i) =
      (φ.distinctVars.idxOf (occurrences φ)[i].lit.1, φ.distinctVars.length + (occurrences φ)[i].clause) := by
  simp [SAT.incidenceGraph]

omit D in
theorem idx_lt_vars (i : Fin (occurrences φ).length) :
    φ.distinctVars.idxOf (occurrences φ)[i].lit.1 < φ.distinctVars.length := by
  have h := (SAT.incidenceGraph_bipartite (List.getElem_mem (edge_lt i))).1
  rwa [edge_eq] at h

theorem position_eq {k : ℕ} (hk : k < φ.distinctVars.length + φ.length) :
    (SAT.incidenceGraph φ).drawingPosition d k = d.positions[k]'(by rwa [D.positions_length]) := by
  have hi : (SAT.incidenceGraph φ).vertices.idxOf k = k := by
    have h1 : k < (SAT.incidenceGraph φ).vertices.length := by simpa [SAT.incidenceGraph] using hk
    have h2 : (SAT.incidenceGraph φ).vertices[k] = k := by simp [SAT.incidenceGraph]
    conv_lhs => rw [← h2]
    exact D.planar.labelsNodup.idxOf_getElem k h1
  rw [Graph.drawingPosition, hi, List.getD_eq_getElem]

theorem position_nonneg {k : ℕ} (hk : k < φ.distinctVars.length + φ.length) :
    0 ≤ ((SAT.incidenceGraph φ).drawingPosition d k).1 ∧
      0 ≤ ((SAT.incidenceGraph φ).drawingPosition d k).2 := by
  rw [D.position_eq hk]; exact D.pos_positions _ (List.getElem_mem _)

theorem position_inj {k l : ℕ} (hk : k < φ.distinctVars.length + φ.length)
    (hl : l < φ.distinctVars.length + φ.length)
    (h : (SAT.incidenceGraph φ).drawingPosition d k = (SAT.incidenceGraph φ).drawingPosition d l) :
    k = l := by
  rw [D.position_eq hk, D.position_eq hl] at h
  exact (List.Nodup.getElem_inj_iff D.planar.positionsNodup).1 h

theorem route_ends (i : Fin (occurrences φ).length) :
    ((d.routes.getD i []).head? = some (varPos φ d (occurrences φ)[i].lit.1) ∧
      (d.routes.getD i []).getLast? = some (clausePos φ d (occurrences φ)[i].clause)) ∨
    ((d.routes.getD i []).head? = some (clausePos φ d (occurrences φ)[i].clause) ∧
      (d.routes.getD i []).getLast? = some (varPos φ d (occurrences φ)[i].lit.1)) := by
  have := D.planar.endpoints i (edge_lt i)
  rwa [edge_eq] at this

omit D in
theorem clause_lt' (i : Fin (occurrences φ).length) :
    φ.distinctVars.length + (occurrences φ)[i].clause < φ.distinctVars.length + φ.length := by
  have := FormulaWires.clause_lt i; omega

theorem varPos_ne_clausePos (i : Fin (occurrences φ).length) {c : ℕ} (hc : c < φ.length) :
    varPos φ d (occurrences φ)[i].lit.1 ≠ clausePos φ d c := by
  intro h
  have := idx_lt_vars i
  have := D.position_inj (by omega) (by omega) h
  omega

theorem path_ends (i : Fin (occurrences φ).length) :
    (path φ d i)[0]? = some (toTile (varPos φ d (occurrences φ)[i].lit.1)) ∧
      (path φ d i)[(path φ d i).length - 1]? =
        some (toTile (clausePos φ d (occurrences φ)[i].clause)) := by
  rw [← List.head?_eq_getElem?, ← List.getLast?_eq_getElem?]
  unfold path line
  rcases D.route_ends i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, List.head?_map, List.getLast?_map, h1, h2]; exact ⟨rfl, rfl⟩
  · have hne : ¬ (d.routes.getD i []).head? = some (varPos φ d (occurrences φ)[i].lit.1) := by
      rw [h1]
      exact fun h => D.varPos_ne_clausePos i (FormulaWires.clause_lt i) (Option.some.inj h).symm
    rw [ite_eq_right hne, List.head?_reverse, List.getLast?_reverse, List.head?_map,
      List.getLast?_map, h1, h2]
    exact ⟨rfl, rfl⟩

theorem mem_support_position {i : Fin (occurrences φ).length} {k : ℕ}
    (hk : k < φ.distinctVars.length + φ.length)
    (h : toTile ((SAT.incidenceGraph φ).drawingPosition d k) ∈ path φ d i) :
    k = φ.distinctVars.idxOf (occurrences φ)[i].lit.1 ∨
      k = φ.distinctVars.length + (occurrences φ)[i].clause := by
  rw [mem_path, line, List.mem_map] at h
  obtain ⟨p, hp, e⟩ := h
  obtain rfl := toTile_inj (D.route_nonneg hp) (D.position_nonneg hk) e
  have := D.planar.avoidsVertices i (edge_lt i) k (by simpa [SAT.incidenceGraph] using hk)
    (.inl ⟨_, hp, rfl⟩)
  rwa [edge_eq] at this

theorem formulaWires : FormulaWires φ (path φ d) (fun v => toTile (varPos φ d v))
    (fun c => toTile (clausePos φ d c)) where
  nodup i := by
    have h : (line d i).Nodup := (D.planar.simple i (edge_lt i)).1.map_on fun p hp q hq h =>
      toTile_inj (D.route_nonneg hp) (D.route_nonneg hq) h
    rcases path_eq φ d i with e | e <;> rw [e]
    exacts [h, List.nodup_reverse.2 h]
  long i := by rw [path_length, line, List.length_map]; exact D.long i i.2
  unit i x y h := by
    have key {x y : ℕ × ℕ} (h : (x, y) ∈ (line d i).consecutivePairs) : ∃ s, Next x s y := by
      rw [line, List.consecutivePairs_map, List.mem_map] at h
      obtain ⟨⟨p, q⟩, hpq, e⟩ := h
      cases e
      exact toTile_next (D.route_nonneg (List.fst_mem_of_mem_consecutivePairs hpq))
        (D.route_nonneg (List.snd_mem_of_mem_consecutivePairs hpq)) (D.unit i i.2 _ hpq)
    rcases adj_path.1 (.inl h) with h | h
    · exact key h
    · obtain ⟨s, hs⟩ := key h
      exact ⟨_, hs.symm⟩
  meet i j x hij hi hj := by
    rw [mem_path, line, List.mem_map] at hi hj
    obtain ⟨p, hp, rfl⟩ := hi
    obtain ⟨q, hq, e⟩ := hj
    obtain rfl := toTile_inj (D.route_nonneg hq) (D.route_nonneg hp) e
    obtain ⟨v, -, hv, -, hpv⟩ := D.planar.contacts i (edge_lt i) j (edge_lt j)
      (fun h => hij (Fin.ext h)) (realPoint q) (.inl ⟨_, hp, rfl⟩) (.inl ⟨_, hq, rfl⟩)
    obtain rfl := realPoint_injective hpv
    obtain ⟨h1, h2⟩ := D.path_ends i
    rw [edge_eq] at hv
    rcases hv with rfl | rfl
    · exact .inl h1
    · exact .inr h2
  head i := (D.path_ends i).1
  last i := (D.path_ends i).2
  vp_inj i j h := by
    have hi := idx_lt_vars i
    have hj := idx_lt_vars j
    have := D.position_inj (by omega) (by omega)
      (toTile_inj (D.position_nonneg (by omega)) (D.position_nonneg (by omega)) h)
    exact (List.idxOf_inj (List.idxOf_lt_length_iff.1 hi)).1 this
  vp_ne i c hc h := D.varPos_ne_clausePos i hc (by
    have hi := idx_lt_vars i
    exact toTile_inj (D.position_nonneg (by omega)) (D.position_nonneg (by omega)) h)
  cp_mem i c hc h := by
    have hi := idx_lt_vars i
    rcases D.mem_support_position (by omega) h with h | h <;> omega

/-! ### The computed lists -/

theorem mem_segs {x y : ℕ × ℕ} {b : Bool} : ((x, y), b) ∈ segs φ d ↔
    ∃ i : Fin (occurrences φ).length, (occurrences φ)[i].lit.2 = b ∧
      (x, y) ∈ (line d i).consecutivePairs := by
  simp only [segs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r, o⟩, hro, e, he, rfl, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hro
    rw [List.getElem?_zip_eq_some] at hi
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi.2
    refine ⟨⟨i, h1⟩, by simp only [Fin.getElem_fin, h2], ?_⟩
    simpa only [line, List.getD_eq_getElem?_getD, hi.1, Option.getD_some] using he
  · rintro ⟨i, hb, h⟩
    refine ⟨(d.routes.getD i [], (occurrences φ)[i]), ?_, (x, y), h, rfl, hb⟩
    refine List.mem_iff_getElem?.2 ⟨i, List.getElem?_zip_eq_some.2 ⟨?_, List.getElem?_eq_getElem i.2⟩⟩
    have : (i : ℕ) < d.routes.length := by rw [D.routes_length]; exact i.2
    rw [List.getD_eq_getElem _ _ this, List.getElem?_eq_getElem this]

theorem mem_nands {x : ℕ × ℕ} : x ∈ nands φ d ↔
    (∃ c < φ.length, x = toTile (clausePos φ d c)) ∨ Inside (path φ d) x := by
  rw [nands, List.mem_append]
  refine or_congr ?_ ?_
  · rw [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hp
      have hc' : c < φ.length := by
        rw [List.length_drop, D.positions_length] at hc; omega
      refine ⟨c, hc', ?_⟩
      rw [clausePos, D.position_eq (by omega), List.getElem_drop]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [clausePos, D.position_eq (by omega)]
      refine List.mem_iff_getElem.2 ⟨c, by rw [List.length_drop, D.positions_length]; omega, ?_⟩
      rw [List.getElem_drop]
  · have key (i : Fin (occurrences φ).length) : x ∈ (line d i).tail.dropLast ↔
        ∃ j, (path φ d i)[j]? = some x ∧ 0 < j ∧ j + 1 < (path φ d i).length := by
      rw [← mem_inside_iff]
      rcases path_eq φ d i with h | h <;> rw [h]
      rw [inside_reverse]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨r, hr, h⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hi' : i < (occurrences φ).length := by rwa [← D.routes_length]
      refine ⟨⟨i, hi'⟩, (key _).1 ?_⟩
      rwa [line, List.getD_eq_getElem _ _ hi]
    · rintro ⟨i, h⟩
      exact ⟨_, D.route_mem i, (key i).2 h⟩

theorem ports_iff {x : ℕ × ℕ} {s : Side} :
    (tileKey (segs φ d) (nands φ d) x).ports s = true ↔ HasPort (path φ d) x s := by
  rw [tileKey_ports]
  simp only [D.mem_segs, HasPort, adj_path]
  constructor
  · rintro ⟨q, b, h, ⟨i, -, h'⟩ | ⟨i, -, h'⟩⟩
    exacts [⟨i, q, h, .inl h'⟩, ⟨i, q, h, .inr h'⟩]
  · rintro ⟨i, q, h, h' | h'⟩
    exacts [⟨q, _, h, .inl ⟨i, rfl, h'⟩⟩, ⟨q, _, h, .inr ⟨i, rfl, h'⟩⟩]

theorem signSides_iff {x : ℕ × ℕ} {s : Side} {b : Bool} :
    (signSides (segs φ d) b x).get s = true ↔ SignPort (path φ d) b x s := by
  rw [signSides_get]
  simp only [D.mem_segs, SignPort, adj_path]
  constructor
  · rintro ⟨q, h, ⟨i, hb, h'⟩ | ⟨i, hb, h'⟩⟩
    exacts [⟨i, q, hb, h, .inl h'⟩, ⟨i, q, hb, h, .inr h'⟩]
  · rintro ⟨i, q, hb, h, h' | h'⟩
    exacts [⟨q, h, .inl ⟨i, hb, h'⟩⟩, ⟨q, h, .inr ⟨i, hb, h'⟩⟩]

/-- No tile has four ports. -/
theorem exists_no_port (hw : ∀ c ∈ φ, c.length ≤ 3) (hc : ∀ v, φ.vars.count v ≤ 3) (x : ℕ × ℕ) :
    ∃ s, ¬ HasPort (path φ d) x s := by
  have W := D.formulaWires
  by_contra hall
  push Not at hall
  by_cases hin : Inside (path φ d) x
  · obtain ⟨i, j, hj, h0, h1⟩ := hin
    obtain ⟨s, t, _, _, -, -, -, -, -, h⟩ := W.toWires.inside_ports hj h0 h1
    have h (r : Side) : r = s ∨ r = t := (h r).1 (hall r)
    revert h; cases s <;> cases t <;> decide
  · choose i y hn ha using hall
    have hm (s : Side) : x ∈ path φ d (i s) := (ha s).elim (fun h => h.mem.1) fun h => h.mem.2
    by_cases hx : ∃ c < φ.length, x = toTile (clausePos φ d c)
    · obtain ⟨c, hcl, rfl⟩ := hx
      have hci (s : Side) : c = (occurrences φ)[i s].clause := W.cp_mem _ c hcl (hm s)
      have hinj : Function.Injective i := by
        intro s t hst
        have h1 := W.adj_clause (hci s ▸ ha s)
        have h2 := W.adj_clause (hci t ▸ ha t)
        rw [← hci s] at h1
        rw [← hci t, ← hst] at h2
        obtain ⟨j, a, b⟩ := h1
        obtain ⟨k, a', b'⟩ := h2
        have := idx_unique (W.nodup _) b b'
        obtain rfl : j = k := by omega
        have : y s = y t := Option.some.inj (a.symm.trans a')
        exact (hn s).side_unique (this ▸ hn t)
      have h4 := four_le_count (occurrences φ) Occurrence.clause c i hinj fun s => (hci s).symm
      rw [count_map_clause_occurrences, List.getD_eq_getElem _ _ hcl] at h4
      have := hw _ (List.getElem_mem hcl)
      omega
    · have hv (s : Side) : x = toTile (varPos φ d (occurrences φ)[i s].lit.1) :=
        (W.end_cases hin (hm s)).resolve_right fun e => hx ⟨_, FormulaWires.clause_lt _, e⟩
      have hinj : Function.Injective i := by
        intro s t hst
        have h1 := W.adj_variable (hv s ▸ ha s)
        have h2 := W.adj_variable (hv t ▸ ha t)
        rw [← hst] at h2
        obtain ⟨j, a, b⟩ := h1
        obtain ⟨k, a', b'⟩ := h2
        obtain rfl := idx_unique (W.nodup _) a a'
        have : y s = y t := Option.some.inj (b.symm.trans b')
        exact (hn s).side_unique (this ▸ hn t)
      have h4 := four_le_count (occurrences φ) (fun o => o.lit.1) (occurrences φ)[i .left].lit.1 i hinj
        fun s => W.vp_inj _ _ ((hv s).symm.trans (hv .left))
      rw [map_occurrences] at h4
      have := hc (occurrences φ)[i .left].lit.1
      omega

theorem segsOK (hw : ∀ c ∈ φ, c.length ≤ 3) (hc : ∀ v, φ.vars.count v ≤ 3) :
    SegsOK placementTiles (segs φ d) (nands φ d) (tiles d) where
  small x := by
    have W := D.formulaWires
    have h0 (s : Side) : Four.get (false, false, false, false) s = false := by cases s <;> rfl
    obtain ⟨s, hs⟩ := D.exists_no_port hw hc x
    change Key.small _ = true
    rw [Key.small, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨List.any_eq_true.2 ⟨s, mem_sides s, ?_⟩, List.all_eq_true.2 fun t _ => ?_⟩, ?_⟩
    · rw [← D.ports_iff] at hs; simpa using hs
    · unfold tileKey
      split
      · simp [h0]
      · by_contra h
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, D.signSides_iff] at h
        obtain ⟨⟨i, y, hi, hn, ha⟩, j, z, hj, hn', ha'⟩ := h
        obtain rfl := hn.unique hn'
        obtain rfl := W.toWires.wire_unique ha ha'
        rw [hi] at hj; exact absurd hj (by decide)
    · unfold tileKey
      split <;> simp
  next e he := by
    obtain ⟨⟨x, y⟩, b⟩ := e
    obtain ⟨i, -, h⟩ := D.mem_segs.1 he
    rcases adj_path.2 (.inl h) with h | h
    · exact D.formulaWires.unit i _ _ h
    · obtain ⟨s, hs⟩ := D.formulaWires.unit i _ _ h
      exact ⟨_, hs.symm⟩
  mem e he := by
    obtain ⟨⟨x, y⟩, b⟩ := e
    obtain ⟨i, -, h⟩ := D.mem_segs.1 he
    have key {z : ℕ × ℕ} (hz : z ∈ line d i) : z ∈ tiles d :=
      List.mem_append_right _ (List.mem_flatMap.2 ⟨_, D.route_mem i, hz⟩)
    exact ⟨key (List.fst_mem_of_mem_consecutivePairs h), key (List.snd_mem_of_mem_consecutivePairs h)⟩
  sub x hx := by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_mem_drop hp))
    · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
      exact List.mem_append_right _ (List.mem_flatMap.2
        ⟨r, hr, List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)⟩)

/-- **The doors of a drawing can be placed legally if and only if the formula is satisfiable.** -/
theorem exists_legal_iff (hw : ∀ c ∈ φ, c.length ≤ 3) (hc : ∀ v, φ.vars.count v ≤ 3) :
    (∃ o, LegalOn 2 (doorsOf placementTiles (segs φ d) (nands φ d) (tiles d)) o) ↔ φ.Satisfiable := by
  classical
  have W := D.formulaWires
  rw [show (2 : ℕ) = placementTiles.F.L from rfl, exists_legal_doorsOf_iff (D.segsOK hw hc),
    ← W.exists_directions_iff]
  have hside (P : Side → Bool) : sides.any P = true ↔ ∃ s, P s = true :=
    List.any_eq_true.trans ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, mem_sides s, h⟩⟩
  have hall (S : Side → Bool) (x : ℕ × ℕ) :
      (tileKey (segs φ d) (nands φ d) x).allowed S = true ↔
        (Inside (path φ d) x → ∃ s, HasPort (path φ d) x s ∧ ¬ S s = true) ∧
          (¬ Inside (path φ d) x →
            EndOK (path φ d) (fun c => toTile (clausePos φ d c)) x fun s => S s = true) := by
    by_cases hN : x ∈ nands φ d
    · have e : (tileKey (segs φ d) (nands φ d) x).allowed S = true ↔
          ∃ s, HasPort (path φ d) x s ∧ ¬ S s = true := by
        simp only [← D.ports_iff]
        simp only [tileKey, ite_eq_left hN, Key.allowed, Key.ports, ite_true, hside]
        refine exists_congr fun s => ?_
        have : Four.get (false, false, false, false) s = false := by cases s <;> rfl
        simp [this]
      rw [e]
      rcases D.mem_nands.1 hN with h | h
      · have hi : ¬ Inside (path φ d) x := by
          obtain ⟨c, hcl, rfl⟩ := h; exact W.clause_not_inside hcl
        simp only [hi, false_imp_iff, not_false_iff, true_imp_iff, true_and, EndOK, h, not_true,
          and_true]
      · simp only [h, true_imp_iff, not_true, false_imp_iff, and_true]
    · have h := D.mem_nands.not.1 hN
      push Not at h
      have hcl : ¬ ∃ c < φ.length, x = toTile (clausePos φ d c) := by
        rintro ⟨c, h1, h2⟩; exact h.1 c h1 h2
      simp only [h.2, false_imp_iff, not_false_iff, true_imp_iff, true_and, EndOK, hcl]
      simp only [tileKey, ite_eq_right hN, Key.allowed, Bool.false_eq_true, ite_false,
        Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, hside, D.signSides_iff]
  constructor
  · rintro ⟨S, h1, h2⟩
    refine ⟨fun x s => S x s = true, fun x s y hn hp => ?_, fun x hx => ((hall _ x).1 (h2 x)).1 hx,
      fun x hx => ((hall _ x).1 (h2 x)).2 hx⟩
    show S x s = true ↔ ¬ S y s.opp = true
    rw [h1 x s y hn (D.ports_iff.2 hp)]; simp
  · rintro ⟨S, h1, h2, h3⟩
    refine ⟨fun x s => decide (S x s), fun x s y hn hp => ?_, fun x => (hall _ x).2
      ⟨fun hx => by simpa using h2 x hx, fun hx => by simpa using h3 x hx⟩⟩
    have := h1 x s y hn (D.ports_iff.1 hp)
    by_cases h : S y s.opp <;> simp [this, h]

end UnitDrawing

end Doors.Tiles
