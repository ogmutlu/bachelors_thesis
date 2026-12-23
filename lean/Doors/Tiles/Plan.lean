import Doors.Tiles.MotionTable
import Doors.Tiles.WireMoves
import Doors.Tiles.Drawing

/-!
# Drawing a graph with one row per vertex and one column per edge

The vertices of a planar graph with three edges at every vertex are numbered from bottom to top. Every
edge has its own column. The vertex `t` lies in the row `2 * t`, in the column of the middle one of its
three edges. An edge leaves its lower vertex horizontally, goes up in its own column, and enters its
upper vertex horizontally. Edges that pass by the row of a vertex have columns outside the range of its
three edges, so that the wires do not meet.
-/

namespace Doors.Tiles

/-! ### One wire -/

/-- The number of steps between two columns. -/
def gap (a c : ℕ) : ℕ := (a - c) + (c - a)

/-- The column after `j` steps from `a` towards `c`. -/
def toward (a c j : ℕ) : ℕ := if a ≤ c then a + j else a - j

/-- The point `j` of the wire from the vertex `s` in the column `a` through the column `c` to the vertex
`d` in the column `b`. -/
def linePoint (a s c d b j : ℕ) : ℕ × ℕ :=
  if j ≤ gap a c then (toward a c j, 2 * s)
  else if j ≤ gap a c + 2 * (d - s) then (c, 2 * s + (j - gap a c))
  else (toward c b (j - gap a c - 2 * (d - s)), 2 * d)

/-- The number of points of a wire. -/
def lineLength (a s c d b : ℕ) : ℕ := gap a c + 2 * (d - s) + gap c b + 1

/-- The points of a wire. -/
def line (a s c d b : ℕ) : List (ℕ × ℕ) := (List.range (lineLength a s c d b)).map (linePoint a s c d b)

theorem line_getElem? {a s c d b j : ℕ} {x : ℕ × ℕ} :
    (line a s c d b)[j]? = some x ↔ j < lineLength a s c d b ∧ linePoint a s c d b j = x := by
  rw [line, List.getElem?_map]
  by_cases h : j < lineLength a s c d b
  · simp [h]
  · simp [h]

theorem line_length {a s c d b : ℕ} : (line a s c d b).length = lineLength a s c d b := by simp [line]

theorem line_inj {a s c d b i j : ℕ} (h : s < d) (hi : i < lineLength a s c d b)
    (hj : j < lineLength a s c d b) (e : linePoint a s c d b i = linePoint a s c d b j) : i = j := by
  unfold linePoint toward gap at e
  unfold lineLength gap at hi hj
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

theorem line_unit {a s c d b j : ℕ} (h : s < d) (hj : j + 1 < lineLength a s c d b) :
    ∃ r, Next (linePoint a s c d b j) r (linePoint a s c d b (j + 1)) := by
  unfold lineLength gap at hj
  have key : (linePoint a s c d b j).1 = (linePoint a s c d b (j + 1)).1 + 1 ∧
        (linePoint a s c d b j).2 = (linePoint a s c d b (j + 1)).2 ∨
      (linePoint a s c d b (j + 1)).1 = (linePoint a s c d b j).1 + 1 ∧
        (linePoint a s c d b j).2 = (linePoint a s c d b (j + 1)).2 ∨
      (linePoint a s c d b (j + 1)).2 = (linePoint a s c d b j).2 + 1 ∧
        (linePoint a s c d b j).1 = (linePoint a s c d b (j + 1)).1 := by
    unfold linePoint toward gap
    split_ifs <;> simp only [and_true] <;> omega
  rcases key with h | h | h
  exacts [⟨.left, h⟩, ⟨.right, h⟩, ⟨.top, h⟩]

/-- Where the points of a wire are. -/
theorem line_cases {a s c d b j x y : ℕ} (h : s < d) (hj : j < lineLength a s c d b)
    (e : linePoint a s c d b j = (x, y)) :
    (y = 2 * s ∧ j ≤ gap a c ∧ x = toward a c j) ∨ (x = c ∧ 2 * s < y ∧ y < 2 * d) ∨
      (y = 2 * d ∧ ∃ i, i ≤ gap c b ∧ x = toward c b i ∧ j = gap a c + 2 * (d - s) + i) := by
  unfold linePoint at e
  unfold lineLength at hj
  split_ifs at e with h1 h2 <;> simp only [Prod.mk.injEq] at e
  · exact .inl ⟨e.2.symm, h1, e.1.symm⟩
  · by_cases hy : y = 2 * d
    · refine .inr (.inr ⟨hy, 0, Nat.zero_le _, ?_, by omega⟩)
      unfold toward; split_ifs <;> omega
    · exact .inr (.inl ⟨e.1.symm, by omega, by omega⟩)
  · exact .inr (.inr ⟨e.2.symm, _, by omega, e.1.symm, by omega⟩)

theorem line_first {a s c d b : ℕ} : linePoint a s c d b 0 = (a, 2 * s) := by
  unfold linePoint toward; simp

theorem line_last {a s c d b : ℕ} (h : s < d) :
    linePoint a s c d b (lineLength a s c d b - 1) = (b, 2 * d) := by
  unfold linePoint lineLength toward gap
  split_ifs <;> simp only [Prod.mk.injEq, and_true] <;> omega

/-- The side of a vertex at which an edge arrives, given the columns of the vertex and of the edge, and
whether it goes up from there. -/
def sideAt (mid col : ℕ) (up : Bool) : Side :=
  if col < mid then .left else if mid < col then .right else if up then .top else .bottom

theorem line_second {a s c d b : ℕ} (h : s < d) :
    Next (a, 2 * s) (sideAt a c true) (linePoint a s c d b 1) := by
  unfold sideAt linePoint toward gap
  split_ifs <;> simp only [Next, and_true] <;> first | omega | simp_all

theorem line_penultimate {a s c d b : ℕ} (h : s < d) :
    Next (b, 2 * d) (sideAt b c false) (linePoint a s c d b (lineLength a s c d b - 2)) := by
  unfold sideAt linePoint toward gap lineLength gap
  split_ifs <;> simp only [Next, and_true] <;> first | omega | simp_all

theorem toward_mem {a c j : ℕ} (h : j ≤ gap a c) :
    (a ≤ toward a c j ∧ toward a c j ≤ c) ∨ (c ≤ toward a c j ∧ toward a c j ≤ a) := by
  unfold toward gap at *; split_ifs <;> omega

theorem toward_eq_left {a c j : ℕ} (_h : j ≤ gap a c) (e : toward a c j = a) : j = 0 := by
  unfold toward gap at *; split_ifs at e <;> omega

theorem toward_eq_right {a c j : ℕ} (h : j ≤ gap a c) (e : toward a c j = c) : j = gap a c := by
  unfold toward gap at *; split_ifs at e <;> omega

/-! ### All wires -/

/-- The numbers and columns of a graph with `m` edges and `n` vertices. The edge `e` goes from the vertex
`src e` up to `dst e`. -/
structure Plan (m n : ℕ) (src dst col mid : ℕ → ℕ) : Prop where
  lt : ∀ e < m, src e < dst e ∧ dst e < n
  inj : ∀ e < m, ∀ f < m, col e = col f → e = f
  /-- Every vertex has three edges, and passing edges avoid them. -/
  star : ∀ t < n, ∃ l c r, (l < m ∧ c < m ∧ r < m) ∧ mid t = col c ∧ (col l < col c ∧ col c < col r) ∧
    (∀ e < m, (src e = t ∨ dst e = t) ↔ (e = l ∨ e = c ∨ e = r)) ∧
    ∀ f < m, src f < t → t < dst f → col f < col l ∨ col r < col f

/-- The wire of an edge. -/
def planPath (src dst col mid : ℕ → ℕ) (e : ℕ) : List (ℕ × ℕ) :=
  line (mid (src e)) (src e) (col e) (dst e) (mid (dst e))

namespace Plan

variable {m n : ℕ} {src dst col mid : ℕ → ℕ} (P : Plan m n src dst col mid)
include P

/-- The place of a point of a wire in the row of a vertex. -/
theorem row_cases {e : ℕ} (he : e < m) {j x t : ℕ}
    (hj : j < lineLength (mid (src e)) (src e) (col e) (dst e) (mid (dst e)))
    (h : linePoint (mid (src e)) (src e) (col e) (dst e) (mid (dst e)) j = (x, 2 * t)) :
    ((src e = t ∨ dst e = t) ∧
        ((mid t ≤ x ∧ x ≤ col e) ∨ (col e ≤ x ∧ x ≤ mid t))) ∨ (x = col e ∧ src e < t ∧ t < dst e) := by
  rcases line_cases (P.lt e he).1 hj h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, i, h2, h3, -⟩
  · obtain rfl : src e = t := by omega
    exact .inl ⟨.inl rfl, h3 ▸ toward_mem h2⟩
  · exact .inr ⟨h1, by omega, by omega⟩
  · obtain rfl : dst e = t := by omega
    exact .inl ⟨.inr rfl, h3 ▸ (toward_mem h2).symm.imp And.symm And.symm |>.imp And.symm And.symm⟩

theorem col_mid {e t : ℕ} (he : e < m) (ht : t < n) (h : src e < t ∧ t < dst e) : col e ≠ mid t := by
  obtain ⟨l, c, r, -, h1, h2, -, h3⟩ := P.star t ht
  have := h3 e he h.1 h.2
  omega

theorem wires : Wires fun e : Fin m => planPath src dst col mid e where
  nodup e := by
    have h := (P.lt e e.2).1
    exact List.Nodup.map_on (fun i hi j hj hij => line_inj h (List.mem_range.1 hi) (List.mem_range.1 hj) hij)
      List.nodup_range
  long e := by
    have h := (P.lt e e.2).1
    rw [planPath, line_length, lineLength]; omega
  unit e x y h := by
    obtain ⟨j, h1, h2⟩ := h
    obtain ⟨-, rfl⟩ := line_getElem?.1 h1
    obtain ⟨hj, rfl⟩ := line_getElem?.1 h2
    exact line_unit (P.lt e e.2).1 hj
  meet e f x hef hx hy := by
    have hne : (e : ℕ) ≠ f := fun h => hef (Fin.ext h)
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨j, hj'⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨hi, ei⟩ := line_getElem?.1 hi'
    obtain ⟨hj, ej⟩ := line_getElem?.1 hj'
    clear hi' hj'
    obtain ⟨u, v⟩ := x
    have le := P.lt e e.2
    have lf := P.lt f f.2
    obtain ⟨t, rfl | rfl⟩ : ∃ t, v = 2 * t ∨ v = 2 * t + 1 := ⟨v / 2, by omega⟩
    · -- the row of a vertex
      have he := P.row_cases e.2 hi ei
      have hf := P.row_cases f.2 hj ej
      have ht : t < n := by omega
      obtain ⟨l, c, r, hm, h1, h2, h3, h4⟩ := P.star t ht
      have se := h3 e e.2
      have sf := h3 f f.2
      have pe := h4 e e.2
      have pf := h4 f f.2
      have hu : u = mid t ∧ (src e = t ∨ dst e = t) := by
        rcases he with ⟨he, he'⟩ | ⟨rfl, he⟩ <;> rcases hf with ⟨hf, hf'⟩ | ⟨hf', hf⟩
        · refine ⟨?_, he⟩
          rcases se.1 he with h | h | h <;> rcases sf.1 hf with h' | h' | h' <;>
            first | exact absurd (h.trans h'.symm) hne | (rw [h] at he'; rw [h'] at hf'; omega)
        · exfalso
          have := pf hf.1 hf.2
          rcases se.1 he with h | h | h <;> rw [h] at he' <;> omega
        · exfalso
          have := pe he.1 he.2
          rcases sf.1 hf with h | h | h <;> rw [h] at hf' <;> omega
        · exact absurd (P.inj e e.2 f f.2 hf') hne
      obtain ⟨rfl, rfl | rfl⟩ := hu
      · exact .inl (line_getElem?.2 ⟨by unfold lineLength; omega, line_first⟩)
      · refine .inr ?_
        change (planPath src dst col mid e)[(planPath src dst col mid e).length - 1]? = _
        rw [planPath, line_length]
        exact line_getElem?.2 ⟨by unfold lineLength; omega, line_last le.1⟩
    · -- between two rows only the columns are used
      exfalso
      refine hne (P.inj e e.2 f f.2 ?_)
      rcases line_cases le.1 hi ei with h | h | h <;> rcases line_cases lf.1 hj ej with h' | h' | h' <;>
        omega

/-- The position of a vertex. -/
theorem adj_up {e t : ℕ} {y : ℕ × ℕ} (he : e < m) (ht : t < n)
    (h : Adj (planPath src dst col mid e) (mid t, 2 * t) y) :
    src e = t ∧ Next (mid t, 2 * t) (sideAt (mid t) (col e) true) y := by
  obtain ⟨j, h1, h2⟩ := h
  obtain ⟨hj, e1⟩ := line_getElem?.1 h1
  obtain ⟨hj', e2⟩ := line_getElem?.1 h2
  have hl := (P.lt e he).1
  rcases line_cases hl hj e1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, i, b, c, d⟩
  · obtain rfl : src e = t := by omega
    obtain rfl := toward_eq_left b c.symm
    exact ⟨rfl, e2 ▸ line_second hl⟩
  · exact absurd a.symm (P.col_mid he ht ⟨by omega, by omega⟩)
  · obtain rfl : dst e = t := by omega
    have := toward_eq_right b c.symm
    unfold lineLength at hj'; omega

theorem adj_down {e t : ℕ} {y : ℕ × ℕ} (he : e < m) (ht : t < n)
    (h : Adj (planPath src dst col mid e) y (mid t, 2 * t)) :
    dst e = t ∧ Next (mid t, 2 * t) (sideAt (mid t) (col e) false) y := by
  obtain ⟨j, h1, h2⟩ := h
  obtain ⟨hj, e1⟩ := line_getElem?.1 h1
  obtain ⟨hj', e2⟩ := line_getElem?.1 h2
  have hl := (P.lt e he).1
  rcases line_cases hl hj' e2 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, i, b, c, d⟩
  · obtain rfl : src e = t := by omega
    exact absurd (toward_eq_left b c.symm) (by omega)
  · exact absurd a.symm (P.col_mid he ht ⟨by omega, by omega⟩)
  · obtain rfl : dst e = t := by omega
    have := toward_eq_right b c.symm
    refine ⟨rfl, ?_⟩
    have := line_penultimate (a := mid (src e)) (c := col e) (b := mid (dst e)) hl
    rwa [show lineLength (mid (src e)) (src e) (col e) (dst e) (mid (dst e)) - 2 = j by
      unfold lineLength; omega, e1] at this

theorem exists_adj_up {e : ℕ} (he : e < m) :
    ∃ y, Adj (planPath src dst col mid e) (mid (src e), 2 * src e) y := by
  have hl := (P.lt e he).1
  exact ⟨_, 0, line_getElem?.2 ⟨by unfold lineLength; omega, line_first⟩,
    line_getElem?.2 ⟨by unfold lineLength; omega, rfl⟩⟩

theorem exists_adj_down {e : ℕ} (he : e < m) :
    ∃ y, Adj (planPath src dst col mid e) y (mid (dst e), 2 * dst e) := by
  have hl := (P.lt e he).1
  refine ⟨_, lineLength (mid (src e)) (src e) (col e) (dst e) (mid (dst e)) - 2,
    line_getElem?.2 ⟨by unfold lineLength; omega, rfl⟩, line_getElem?.2 ⟨by unfold lineLength; omega, ?_⟩⟩
  rw [← line_last hl]; congr 1; unfold lineLength; omega

/-- Vertices do not lie inside wires. -/
theorem not_inside {t : ℕ} (ht : t < n) :
    ¬ Inside (fun e : Fin m => planPath src dst col mid e) (mid t, 2 * t) := by
  rintro ⟨e, j, h1, h2, h3⟩
  obtain ⟨y, hy⟩ : ∃ y, (planPath src dst col mid e)[j + 1]? = some y :=
    ⟨_, List.getElem?_eq_getElem h3⟩
  obtain ⟨z, hz⟩ : ∃ z, (planPath src dst col mid e)[j - 1]? = some z :=
    ⟨_, List.getElem?_eq_getElem (by change j + 1 < (planPath src dst col mid e).length at h3; omega)⟩
  have a := (P.adj_up e.2 ht ⟨j, h1, hy⟩).1
  have b := (P.adj_down e.2 ht ⟨j - 1, hz, by rwa [Nat.sub_add_cancel h2]⟩).1
  have := (P.lt e e.2).1
  omega

/-- The ends of the wires are the vertices. -/
theorem end_cases {e : ℕ} (he : e < m) {x : ℕ × ℕ} (hx : x ∈ planPath src dst col mid e)
    (hi : ¬ Inside (fun e : Fin m => planPath src dst col mid e) x) : ∃ t < n, x = (mid t, 2 * t) := by
  have hl := P.lt e he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
  have hlt := idx_lt hj
  by_cases h0 : j = 0
  · subst h0
    exact ⟨src e, by omega, ((line_getElem?.1 hj).2.symm.trans line_first)⟩
  · by_cases h1 : j + 1 < (planPath src dst col mid e).length
    · exact absurd ⟨⟨e, he⟩, j, hj, by omega, h1⟩ hi
    · refine ⟨dst e, hl.2, ?_⟩
      have := (line_getElem?.1 hj).2
      rw [planPath, line_length] at h1 hlt
      rw [← this, ← line_last hl.1]; congr 1; omega

end Plan

end Doors.Tiles
