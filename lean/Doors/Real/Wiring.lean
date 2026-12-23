import Doors.Real.LayoutComplete
import Doors.Hypotheses

/-!
# Wires from a drawing

Rows are ranks of vertices by height, columns are ranks of the columns of the edges, with four grid
columns per edge.
-/

namespace Doors.Real

open Cslib.Complexity

/-- A constraint with the columns of its wires. -/
structure Con where
  /-- The vertex. -/
  c : ℕ
  /-- The occurrences: variable, sign and offset of the column. -/
  slots : List (ℕ × Bool × ℕ)
  /-- The constraint is a sum. -/
  isSum : Bool
  /-- The constraint is a lower bound. -/
  ge : Bool
  /-- The leftmost column. -/
  mn : ℕ
  /-- The rightmost column. -/
  mx : ℕ
  /-- The column of the centre. -/
  mid : ℕ
  deriving DecidableEq, Repr, Inhabited

namespace Wiring

variable (I : DrawnETRInv)

/-- The number of vertices in a correct drawing. -/
def size : ℕ := I.bars.length

/-- The bar of a vertex. -/
def barOf (v : ℕ) : Bar := I.bars.getD v default

/-- The vertices with a smaller bar. -/
def below (u v : ℕ) : Bool :=
  decide ((barOf I u).height < (barOf I v).height ∨ (barOf I u).height = (barOf I v).height ∧ u < v)

/-- The row of a vertex. -/
def row (v : ℕ) : ℕ := ((List.range (size I)).filter fun u => below I u v).length

/-- The number of columns before `k`. -/
def rank (k : ℕ) : ℕ := (I.columns.filter fun x => decide (x < k)).length

/-- The column of an edge in the drawing. -/
def edgeCol (x c : ℕ) : ℕ := I.columns.getD (I.system.incidenceGraph.edges.idxOf (x, c)) 0

/-- The column of a wire. -/
def wireCol (x c j : ℕ) : ℕ := 4 * rank I (edgeCol I x c) + j + 1

/-- The left end of a variable. -/
def left (x : ℕ) : ℕ := 4 * rank I (barOf I x).left

/-- The right end of a variable. -/
def right (x : ℕ) : ℕ := 4 * rank I ((barOf I x).right + 1)

/-- The sums with their directions. -/
def sums : List (((ℕ × ℕ) × ℕ) × Bool) :=
  (I.system.addLe.map fun c => (c, false)) ++ I.system.addGe.map fun c => (c, true)

/-- The products with their directions. -/
def prods : List ((ℕ × ℕ) × Bool) :=
  (I.system.mulLe.map fun c => (c, false)) ++ I.system.mulGe.map fun c => (c, true)

/-- The smaller number. -/
def low (a b : ℕ) : ℕ := if a ≤ b then a else b

/-- The larger number. -/
def high (a b : ℕ) : ℕ := if a ≤ b then b else a

/-- The constraint for a sum. -/
def sumCon (s : (((ℕ × ℕ) × ℕ) × Bool) × ℕ) : Con :=
  let c := I.system.numVars + I.system.one.length + s.2
  let a0 := wireCol I s.1.1.1.1 c 0
  let a1 := wireCol I s.1.1.1.2 c 1
  let a2 := wireCol I s.1.1.2 c 2
  let mn := low a0 (low a1 a2)
  let mx := high a0 (high a1 a2)
  ⟨c, [(s.1.1.1.1, s.1.2, 0), (s.1.1.1.2, s.1.2, 1), (s.1.1.2, !s.1.2, 2)], true, s.1.2, mn, mx,
    a0 + a1 + a2 - mn - mx⟩

/-- The constraint for a product. -/
def prodCon (s : ((ℕ × ℕ) × Bool) × ℕ) : Con :=
  let c := I.system.numVars + (I.system.one.length + (sums I).length) + s.2
  let a0 := wireCol I s.1.1.1 c 0
  let a1 := wireCol I s.1.1.2 c 2
  ⟨c, [(s.1.1.1, s.1.2, 0), (s.1.1.2, s.1.2, 2)], false, s.1.2, low a0 a1, high a0 a1, low a0 a1 + 1⟩

/-- All constraints. -/
def cons : List Con := (sums I).zipIdx.map (sumCon I) ++ (prods I).zipIdx.map (prodCon I)

/-- The wire of an occurrence. -/
def mkWire (d : Con) (s : ℕ × Bool × ℕ) : Wire :=
  let a := wireCol I s.1 d.c s.2.2
  ⟨row I s.1, row I d.c, a, left I s.1, right I s.1, d.mid,
    if a = d.mn then 0 else if a = d.mx then 2 else 1, s.2.1, decide (s.1 ∈ I.system.one), d.isSum, d.ge⟩

/-- All wires. -/
def wires : List Wire := (cons I).flatMap fun d => d.slots.map (mkWire I d)

/-! ### Ranks -/

theorem length_filter_lt {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = true → q x = true)
    {a : α} (ha : a ∈ l) (h1 : q a = true) (h2 : p a = false) : (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hle : (l.filter p).length ≤ (l.filter q).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact List.countP_mono_left fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [List.filter_cons_of_neg (by simp [h2]), List.filter_cons_of_pos h1, List.length_cons]
      omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ha
      by_cases hb : p b = true
      · rw [List.filter_cons_of_pos hb, List.filter_cons_of_pos (h b (List.mem_cons_self) hb)]
        simpa using this
      · rw [List.filter_cons_of_neg hb]
        by_cases hb' : q b = true
        · rw [List.filter_cons_of_pos hb', List.length_cons]; omega
        · rw [List.filter_cons_of_neg hb']; exact this

variable {I}

theorem below_trans {u v w : ℕ} (h1 : below I u v = true) (h2 : below I v w = true) : below I u w = true := by
  simp only [below, decide_eq_true_eq] at *
  omega

theorem below_irrefl (u : ℕ) : below I u u = false := by simp [below]

theorem row_lt {u v : ℕ} (hu : u < size I) (h : below I u v = true) : row I u < row I v :=
  length_filter_lt (fun _ _ hx => below_trans hx h) (List.mem_range.2 hu) h (below_irrefl u)

theorem below_total {u v : ℕ} (h : u ≠ v) : below I u v = true ∨ below I v u = true := by
  simp only [below, decide_eq_true_eq]
  omega

theorem row_inj {u v : ℕ} (hu : u < size I) (hv : v < size I) (h : row I u = row I v) : u = v := by
  by_contra hne
  rcases below_total hne with h' | h'
  · exact absurd h (row_lt hu h').ne
  · exact absurd h (row_lt hv h').ne'

theorem below_of_row_lt {u v : ℕ} (hv : v < size I) (h : row I u < row I v) : below I u v = true := by
  have hne : u ≠ v := by rintro rfl; exact lt_irrefl _ h
  rcases below_total hne with h' | h'
  · exact h'
  · exact absurd (row_lt hv h') (by omega)

theorem row_lt_size {v : ℕ} (hv : v < size I) : row I v < size I := by
  have := length_filter_lt (l := List.range (size I)) (p := fun u => below I u v) (q := fun _ => true)
    (fun _ _ _ => rfl) (List.mem_range.2 hv) rfl (below_irrefl v)
  simpa [row] using this

theorem rank_mono {k k' : ℕ} (h : k ≤ k') : rank I k ≤ rank I k' := by
  unfold rank
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun x _ hx => by simp only [decide_eq_true_eq] at *; omega

theorem rank_lt {k k' : ℕ} (hk : k ∈ I.columns) (h : k < k') : rank I k < rank I k' :=
  length_filter_lt (fun x _ hx => by simp only [decide_eq_true_eq] at *; omega) hk (by simpa using h) (by simp)

theorem rank_le_length (k : ℕ) : rank I k ≤ I.columns.length := List.length_filter_le _ _

/-! ### The drawing -/

/-- The graph with its drawing. -/
abbrev drawing (I : DrawnETRInv) : DrawnGraph := ⟨I.system.incidenceGraph, I.bars, I.columns⟩

theorem size_eq (hd : (drawing I).IsVisibilityDrawing) :
    size I = I.system.numVars + I.system.constraintVars.length := by
  have := hd.bars_length
  simpa [size, ETRInv.incidenceGraph] using this

theorem bar_eq (hd : (drawing I).IsVisibilityDrawing) {v : ℕ} (hv : v < size I) :
    (drawing I).bar v = barOf I v := by
  have : (List.range (size I)).idxOf v = v := by
    have h : v < (List.range (size I)).length := by simpa using hv
    have := List.nodup_range.idxOf_getElem v h
    simpa using this
  simp only [DrawnGraph.bar, barOf]
  change I.bars.getD ((List.range (I.system.numVars + I.system.constraintVars.length)).idxOf v) default = _
  rw [← size_eq hd, this]

/-- The facts about an edge that the layout needs. -/
theorem edge_facts (hd : (drawing I).IsVisibilityDrawing) {x c : ℕ} (he : (x, c) ∈ I.system.incidenceGraph.edges) :
    edgeCol I x c ∈ I.columns ∧ ((barOf I x).left ≤ edgeCol I x c ∧ edgeCol I x c ≤ (barOf I x).right) ∧
      ((barOf I c).left ≤ edgeCol I x c ∧ edgeCol I x c ≤ (barOf I c).right) ∧ x < size I ∧ c < size I ∧ x ≠ c ∧
        ∀ v < size I, v ≠ x → v ≠ c → (barOf I v).left ≤ edgeCol I x c → edgeCol I x c ≤ (barOf I v).right →
          (barOf I v).height < min (barOf I x).height (barOf I c).height ∨
            max (barOf I x).height (barOf I c).height < (barOf I v).height := by
  have hi := List.idxOf_lt_length_iff.2 he
  have hl : I.columns.length = I.system.incidenceGraph.edges.length := hd.columns_length
  have e : I.system.incidenceGraph.edges[I.system.incidenceGraph.edges.idxOf (x, c)] = (x, c) := List.getElem_idxOf hi
  obtain ⟨v1, v2, v3⟩ := hd.edges_valid _ he
  have v1 : x < size I := size_eq hd ▸ List.mem_range.1 v1
  have v2 : c < size I := size_eq hd ▸ List.mem_range.1 v2
  have := hd.edges_visible _ hi
  simp only [e] at this
  obtain ⟨h1, h2, -, h4⟩ := this
  rw [bar_eq hd v1, bar_eq hd v2] at h4
  rw [bar_eq hd v1] at h1
  rw [bar_eq hd v2] at h2
  refine ⟨?_, h1, h2, v1, v2, v3, fun v hv n1 n2 l1 l2 => ?_⟩
  · unfold edgeCol
    rw [List.getD_eq_getElem _ _ (hl ▸ hi)]
    exact List.getElem_mem _
  · have := h4 v (List.mem_range.2 (size_eq hd ▸ hv)) n1 n2
    rw [bar_eq hd hv] at this
    exact this l1 l2

theorem edgeCol_inj (hd : (drawing I).IsVisibilityDrawing) {x c x' c' : ℕ}
    (he : (x, c) ∈ I.system.incidenceGraph.edges) (he' : (x', c') ∈ I.system.incidenceGraph.edges)
    (h : edgeCol I x c = edgeCol I x' c') : x = x' ∧ c = c' := by
  have hi := List.idxOf_lt_length_iff.2 he
  have hi' := List.idxOf_lt_length_iff.2 he'
  have hl : I.columns.length = I.system.incidenceGraph.edges.length := hd.columns_length
  unfold edgeCol at h
  rw [List.getD_eq_getElem _ _ (hl ▸ hi), List.getD_eq_getElem _ _ (hl ▸ hi')] at h
  have := (hd.columns_nodup.getElem_inj_iff).1 h
  exact Prod.ext_iff.1 ((List.idxOf_inj he).1 this)

/-- An edge that passes the row of a vertex does not meet its bar. -/
theorem pass (hd : (drawing I).IsVisibilityDrawing) {x c v : ℕ} (he : (x, c) ∈ I.system.incidenceGraph.edges)
    (hv : v < size I) (h : (row I x < row I v ∧ row I v < row I c) ∨ (row I c < row I v ∧ row I v < row I x)) :
    edgeCol I x c < (barOf I v).left ∨ (barOf I v).right < edgeCol I x c := by
  obtain ⟨-, -, -, h1, h2, -, h3⟩ := edge_facts hd he
  by_contra hc
  have n1 : v ≠ x := by rintro rfl; omega
  have n2 : v ≠ c := by rintro rfl; omega
  have := h3 v hv n1 n2 (by omega) (by omega)
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · have a := below_of_row_lt hv a
    have b := below_of_row_lt h2 b
    simp only [below, decide_eq_true_eq] at a b
    omega
  · have a := below_of_row_lt hv a
    have b := below_of_row_lt h1 b
    simp only [below, decide_eq_true_eq] at a b
    omega

/-! ### The constraints -/

/-- What the layout needs to know about a constraint. -/
structure ConOk (I : DrawnETRInv) (d : Con) : Prop where
  edges : ∀ s ∈ d.slots, (s.1, d.c) ∈ I.system.incidenceGraph.edges
  offset : ∀ s ∈ d.slots, s.2.2 < 3
  slots_inj : ∀ s ∈ d.slots, ∀ s' ∈ d.slots, s.2.2 = s'.2.2 → s = s'
  mn_ex : ∃ s ∈ d.slots, wireCol I s.1 d.c s.2.2 = d.mn
  mx_ex : ∃ s ∈ d.slots, wireCol I s.1 d.c s.2.2 = d.mx
  mid_ex : d.isSum = true → ∃ s ∈ d.slots, wireCol I s.1 d.c s.2.2 = d.mid
  lt : d.mn < d.mid ∧ d.mid < d.mx
  cases : ∀ s ∈ d.slots, wireCol I s.1 d.c s.2.2 = d.mn ∨ wireCol I s.1 d.c s.2.2 = d.mx ∨
    (d.isSum = true ∧ wireCol I s.1 d.c s.2.2 = d.mid)

theorem wireCol_inj (hd : (drawing I).IsVisibilityDrawing) {x c j x' c' j' : ℕ}
    (he : (x, c) ∈ I.system.incidenceGraph.edges) (he' : (x', c') ∈ I.system.incidenceGraph.edges)
    (hj : j < 3) (hj' : j' < 3) (h : wireCol I x c j = wireCol I x' c' j') : (x = x' ∧ c = c') ∧ j = j' := by
  unfold wireCol at h
  have h1 := (edge_facts hd he).1
  have h2 := (edge_facts hd he').1
  refine ⟨edgeCol_inj hd he he' ?_, by omega⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := rank_lt h1 hlt; omega
  · have := rank_lt h2 hlt; omega

/-- **The wires satisfy all conditions of the layout.** -/
theorem wires_good (hd : (drawing I).IsVisibilityDrawing) (hc : ∀ d ∈ cons I, ConOk I d)
    (hinj : ∀ d ∈ cons I, ∀ d' ∈ cons I, d.c = d'.c → d = d')
    (hvc : ∀ d ∈ cons I, ∀ s ∈ d.slots, s.1 < I.system.numVars ∧ I.system.numVars ≤ d.c) : Good (wires I) := by
  have mem {w : Wire} (hw : w ∈ wires I) : ∃ d ∈ cons I, ∃ s ∈ d.slots, w = mkWire I d s := by
    obtain ⟨d, h1, h2⟩ := List.mem_flatMap.1 hw
    obtain ⟨s, h3, rfl⟩ := List.mem_map.1 h2
    exact ⟨d, h1, s, h3, rfl⟩
  have mem' {d : Con} (h1 : d ∈ cons I) {s : ℕ × Bool × ℕ} (h2 : s ∈ d.slots) : mkWire I d s ∈ wires I :=
    List.mem_flatMap.2 ⟨d, h1, List.mem_map_of_mem h2⟩
  have facts {d : Con} (h1 : d ∈ cons I) {s : ℕ × Bool × ℕ} (h2 : s ∈ d.slots) := edge_facts hd ((hc d h1).edges s h2)
  have conEq {d d' : Con} (h1 : d ∈ cons I) (h1' : d' ∈ cons I) {s s' : ℕ × Bool × ℕ} (h2 : s ∈ d.slots)
      (h2' : s' ∈ d'.slots) (h : row I d.c = row I d'.c) : d = d' :=
    hinj d h1 d' h1' (row_inj (facts h1 h2).2.2.2.2.1 (facts h1' h2').2.2.2.2.1 h)
  have posEq {d : Con} (h1 : d ∈ cons I) {s : ℕ × Bool × ℕ} (h2 : s ∈ d.slots) :
      ((mkWire I d s).pos = 0 ∧ (mkWire I d s).col = d.mn) ∨ ((mkWire I d s).pos = 1 ∧ (mkWire I d s).col = d.mid ∧
        d.isSum = true) ∨ ((mkWire I d s).pos = 2 ∧ (mkWire I d s).col = d.mx) := by
    have lt := (hc d h1).lt
    simp only [mkWire]
    rcases (hc d h1).cases s h2 with e | e | ⟨e', e⟩
    · left; simp [e]
    · right; right
      have : d.mx ≠ d.mn := by omega
      simp [e, this]
    · right; left
      have a : d.mid ≠ d.mn := by omega
      have b : d.mid ≠ d.mx := by omega
      simp [e, a, b, e']
  constructor
  · intro w hw w' hw' h
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    obtain ⟨d', h1', s', h2', rfl⟩ := mem hw'
    obtain ⟨⟨e1, e2⟩, e3⟩ := wireCol_inj hd ((hc d h1).edges s h2) ((hc d' h1').edges s' h2') ((hc d h1).offset s h2)
      ((hc d' h1').offset s' h2') h
    obtain rfl := hinj d h1 d' h1' e2
    rw [(hc d h1).slots_inj s h2 s' h2' e3]
  · intro w hw w' hw' h
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    obtain ⟨d', h1', s', h2', rfl⟩ := mem hw'
    have := row_inj (facts h1 h2).2.2.2.1 (facts h1' h2').2.2.2.2.1 h
    have a := (hvc d h1 s h2).1
    have b := (hvc d' h1' s' h2').2
    omega
  · intro w hw w' hw' h
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    obtain ⟨d', h1', s', h2', rfl⟩ := mem hw'
    have := row_inj (facts h1 h2).2.2.2.1 (facts h1' h2').2.2.2.1 h
    simp [mkWire, this]
  · intro w hw
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    have f := facts h1 h2
    have o := (hc d h1).offset s h2
    have a := rank_mono (I := I) f.2.1.1
    have b := rank_lt f.1 (Nat.lt_succ_of_le f.2.1.2)
    simp only [mkWire, left, right, wireCol]
    simp only [Nat.succ_eq_add_one] at b
    omega
  · intro w hw w' hw' h
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    obtain ⟨d', h1', s', h2', rfl⟩ := mem hw'
    obtain rfl := conEq h1 h1' h2 h2' h
    simp [mkWire]
  · intro w hw
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    have lt := (hc d h1).lt
    have e : (mkWire I d s).mid = d.mid := rfl
    have e' : (mkWire I d s).isSum = d.isSum := rfl
    rw [e, e']
    rcases posEq h1 h2 with ⟨p, q⟩ | ⟨p, q, r⟩ | ⟨p, q⟩
    · left; omega
    · right; left; exact ⟨p, q, r⟩
    · right; right; omega
  · intro w hw w' hw' h hp
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    obtain ⟨d', h1', s', h2', rfl⟩ := mem hw'
    obtain rfl := conEq h1 h1' h2 h2' h
    have e : (mkWire I d s).col = (mkWire I d s').col := by
      rcases posEq h1 h2 with ⟨p, q⟩ | ⟨p, q, -⟩ | ⟨p, q⟩ <;> rcases posEq h1 h2' with ⟨p', q'⟩ | ⟨p', q', -⟩ | ⟨p', q'⟩ <;>
        omega
    obtain ⟨-, e3⟩ := wireCol_inj hd ((hc d h1).edges s h2) ((hc d h1).edges s' h2') ((hc d h1).offset s h2)
      ((hc d h1).offset s' h2') e
    rw [(hc d h1).slots_inj s h2 s' h2' e3]
  · intro w hw p hp
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    have lt := (hc d h1).lt
    rcases hp with rfl | rfl | ⟨rfl, hs⟩
    · obtain ⟨s', h2', e⟩ := (hc d h1).mn_ex
      refine ⟨_, mem' h1 h2', rfl, ?_⟩
      simp [mkWire, e]
    · obtain ⟨s', h2', e⟩ := (hc d h1).mx_ex
      refine ⟨_, mem' h1 h2', rfl, ?_⟩
      have : d.mx ≠ d.mn := by omega
      simp [mkWire, e, this]
    · obtain ⟨s', h2', e⟩ := (hc d h1).mid_ex hs
      refine ⟨_, mem' h1 h2', rfl, ?_⟩
      have a : d.mid ≠ d.mn := by omega
      have b : d.mid ≠ d.mx := by omega
      simp [mkWire, e, a, b]
  · intro w hw w' hw' h
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    obtain ⟨d', h1', s', h2', rfl⟩ := mem hw'
    have f := facts h1 h2
    have o := (hc d h1).offset s h2
    have p := pass hd ((hc d h1).edges s h2) (facts h1' h2').2.2.2.1 h
    simp only [mkWire, left, right, wireCol]
    rcases p with p | p
    · have := rank_lt f.1 p; omega
    · have := rank_mono (I := I) (Nat.succ_le_of_lt p)
      simp only [Nat.succ_eq_add_one] at this
      omega
  · intro w hw w' hw' w'' hw'' h hb _ _
    obtain ⟨d, h1, s, h2, rfl⟩ := mem hw
    obtain ⟨d', h1', s', h2', rfl⟩ := mem hw'
    obtain ⟨d'', h1'', s'', h2'', rfl⟩ := mem hw''
    obtain rfl := conEq h1'' h1' h2'' h2' hb
    have f := facts h1 h2
    have f' := facts h1' h2'
    have f'' := facts h1' h2''
    have o := (hc d h1).offset s h2
    have o' := (hc _ h1').offset s' h2'
    have o'' := (hc _ h1').offset s'' h2''
    have p := pass hd ((hc d h1).edges s h2) f'.2.2.2.2.1 h
    simp only [mkWire, wireCol]
    rcases p with p | p
    · have := rank_lt (I := I) f.1 (lt_of_lt_of_le p f'.2.2.1.1); omega
    · have := rank_lt (I := I) f''.1 (lt_of_le_of_lt f''.2.2.1.2 p); omega

end Wiring

end Doors.Real
