import Doors.Drawing
import CslibFrontier.Computability.Complexity.Problems.Coloring

/-!
# Tiles for Planar 3-Coloring

A graph is drawn on a grid: each vertex is a horizontal wire, and each edge is a vertical wire from
the row of one end to the row of the other. A wire carries a color. Where two wires cross, there is
the crossover gadget of Garey, Johnson and Stockmeyer.

The corners of a tile have the names `0` (left), `1` (bottom), `2` (right) and `3` (top); the names
`4` to `12` are inner vertices. All `x`-coordinates are shifted by one tile, because the left bar
reaches into the previous tile.
-/

namespace Doors.Coloring

/-- The kinds of tiles: a crossing, the start of an edge, and the end of an edge. -/
inductive TK
  | cross | first | last
  deriving DecidableEq, Fintype, Repr

/-- The bars of the vertices: left end, right end, height. -/
def TK.bars : TK → List (ℕ × ℕ × ℕ)
  | cross => [(21, 34, 6), (29, 50, 0), (47, 60, 6), (29, 50, 9), (31, 39, 2), (30, 42, 1), (42, 50, 2), (37, 48, 4), (32,
    36, 3), (28, 30, 3), (43, 51, 1), (40, 47, 5), (39, 46, 3)]
  | first => [(21, 34, 6), (29, 50, 0), (47, 60, 6), (29, 50, 9), (29, 47, 4), (28, 48, 2), (30, 32, 7), (31, 49, 8), (27,
    27, 3), (49, 49, 1), (50, 50, 4), (51, 51, 5), (26, 26, 8)]
  | last => [(21, 34, 6), (29, 50, 0), (47, 60, 6), (29, 50, 9), (27, 51, 8), (28, 50, 7), (26, 26, 7), (26, 26, 2), (35,
    35, 6), (26, 26, 3), (27, 27, 4), (26, 26, 5), (26, 26, 8)]

/-- The edges, with their columns. -/
def TK.edges : TK → List (ℕ × ℕ × ℕ)
  | cross => [(0, 4, 31), (0, 8, 32), (0, 9, 28), (1, 5, 33), (1, 9, 29), (1, 10, 50), (2, 6, 49), (2, 10, 51), (2, 11,
    47), (3, 7, 37), (3, 8, 35), (3, 11, 40), (4, 5, 34), (4, 7, 38), (4, 8, 36), (4, 12, 39), (5, 6, 42), (5, 9,
    30), (5, 12, 41), (6, 7, 48), (6, 10, 43), (6, 12, 44), (7, 11, 45), (7, 12, 46)]
  | first => [(0, 4, 34), (0, 5, 28), (4, 5, 29), (2, 4, 47), (2, 5, 48), (3, 6, 30), (3, 7, 49), (6, 7, 31), (0, 6, 32),
    (0, 7, 33)]
  | last => [(0, 4, 27), (0, 5, 28), (4, 5, 49), (2, 4, 51), (2, 5, 50), (1, 2, 48)]

/-- The bar of a name. -/
def TK.bar (k : TK) (v : ℕ) : ℕ × ℕ × ℕ := k.bars.getD v (0, 0, 0)

/-- Colors of the inner vertices, for given colors of the left and of the bottom vertex. -/
def TK.fill : TK → ℕ → ℕ → List ℕ
  | cross, 0, 0 => [1, 2, 1, 2, 2, 1, 2, 1, 0] | cross, 0, 1 => [1, 0, 1, 0, 2, 2, 2, 2, 2]
  | cross, 0, 2 => [2, 0, 2, 0, 1, 1, 1, 1, 1] | cross, 1, 0 => [0, 1, 0, 1, 2, 2, 2, 2, 2]
  | cross, 1, 1 => [0, 2, 0, 2, 2, 0, 2, 0, 1] | cross, 1, 2 => [2, 1, 2, 1, 0, 0, 0, 0, 0]
  | cross, 2, 0 => [0, 2, 0, 2, 1, 1, 1, 1, 1] | cross, 2, 1 => [1, 2, 1, 2, 0, 0, 0, 0, 0]
  | cross, 2, 2 => [0, 1, 0, 1, 1, 0, 1, 0, 2]
  | first, 0, _ => [1, 2, 1, 2] | first, 1, _ => [0, 2, 0, 2] | first, 2, _ => [0, 1, 0, 1]
  | last, 0, _ => [1, 2] | last, 1, _ => [0, 2] | last, 2, _ => [0, 1]
  | _, _, _ => []

/-- The relation between the corners: left, bottom, right, top. -/
def TK.rel (k : TK) (l b r t : ℕ) : Bool :=
  decide (l = r) && match k with
    | cross => decide (b = t) | first => decide (t = l) | last => decide (b ≠ l)

/-- The colors of all vertices of a tile, for given colors of the left, the bottom and the top vertex. -/
def TK.color (k : TK) (h v t x : ℕ) : ℕ :=
  if x = 0 ∨ x = 2 then h else if x = 1 then v else if x = 3 then t else (k.fill h v).getD (x - 4) 0

theorem color_lt : ∀ k : TK, ∀ h < 3, ∀ v < 3, ∀ t < 3, ∀ x < 13, k.color h v t x < 3 := by decide +kernel

/-- **Completeness of the tiles.** -/
theorem color_ne : ∀ k : TK, ∀ h < 3, ∀ v < 3, ∀ t < 3, k.rel h v h t = true → ∀ e ∈ k.edges,
    k.color h v t e.1 ≠ k.color h v t e.2.1 := by
  decide +kernel

/-- Goes through all colorings of the names `0, 1, …`, given as reversed lists. -/
def search (E : List (ℕ × ℕ × ℕ)) (P : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, l => P l
  | n + 1, l => [0, 1, 2].all fun c =>
      (E.any fun e => (decide (e.1 = l.length) && decide (l.reverse.getD e.2.1 3 = c)) ||
        (decide (e.2.1 = l.length) && decide (l.reverse.getD e.1 3 = c))) || search E P n (c :: l)

theorem search_sound {E : List (ℕ × ℕ × ℕ)} {P : List ℕ → Bool} {f : ℕ → ℕ} (hf : ∀ v, f v < 3)
    (hE : ∀ e ∈ E, f e.1 ≠ f e.2.1) : ∀ n k, search E P n ((List.range k).map f).reverse = true →
      P ((List.range (k + n)).map f).reverse = true := by
  intro n
  induction n with
  | zero => intro k h; exact h
  | succ n ih =>
    intro k h
    simp only [search, List.all_eq_true, Bool.or_eq_true, List.length_reverse, List.length_map, List.length_range,
      List.reverse_reverse] at h
    have hk := h (f k) (by have := hf k; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have get : ∀ v, ((List.range k).map f).getD v 3 = f k → f v = f k ∧ v < k := by
      intro v hv
      by_cases hvk : v < k
      · rw [List.getD_eq_getElem _ _ (by simpa using hvk)] at hv
        exact ⟨by simpa using hv, hvk⟩
      · rw [List.getD_eq_default _ _ (by simpa using hvk)] at hv
        have := hf k; omega
    rcases hk with hk | hk
    · exfalso
      simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hk
      · exact hE e he (by rw [h1]; exact (get _ h2).1.symm)
      · exact hE e he (by rw [h1]; exact (get _ h2).1)
    · have e : ((List.range (k + 1)).map f).reverse = f k :: ((List.range k).map f).reverse := by
        simp [List.range_succ]
      rw [← e] at hk
      have := ih (k + 1) hk
      rwa [show k + 1 + n = k + (n + 1) by omega] at this

/-- The number of vertices of the tile that have edges. -/
def TK.size : TK → ℕ
  | cross => 13 | first => 8 | last => 6

theorem search_all : ∀ k : TK, search k.edges (fun l => k.rel (l.reverse.getD 0 0) (l.reverse.getD 1 0) (l.reverse.getD 2 0)
    (l.reverse.getD 3 0)) k.size [] = true := by decide +kernel

/-- **Soundness of the tiles.** -/
theorem corners (k : TK) {f : ℕ → ℕ} (hf : ∀ v, f v < 3) (hE : ∀ e ∈ k.edges, f e.1 ≠ f e.2.1) :
    k.rel (f 0) (f 1) (f 2) (f 3) = true := by
  have := search_sound hf hE k.size 0 (search_all k)
  cases k <;> simpa [List.range_succ, TK.size] using this

/-! ### The drawing of a tile -/

theorem edges_lt : ∀ k : TK, ∀ e ∈ k.edges, e.1 < 13 ∧ e.2.1 < 13 ∧ e.1 ≠ e.2.1 ∧ 26 ≤ e.2.2 ∧ e.2.2 < 52 := by decide +kernel

theorem columns_ne : ∀ k : TK, (k.edges.map fun e => e.2.2).Nodup := by decide +kernel

theorem corner_bars : ∀ k : TK, k.bar 0 = (21, 34, 6) ∧ k.bar 1 = (29, 50, 0) ∧ k.bar 2 = (47, 60, 6) ∧
    k.bar 3 = (29, 50, 9) := by decide +kernel

theorem inner_bars : ∀ k : TK, ∀ v < 13, 4 ≤ v → 26 ≤ (k.bar v).1 ∧ (k.bar v).1 ≤ (k.bar v).2.1 ∧ (k.bar v).2.1 < 52 ∧
    0 < (k.bar v).2.2 ∧ (k.bar v).2.2 < 9 := by decide +kernel

theorem bars_apart : ∀ k : TK, ∀ v < 13, ∀ w < 13, v ≠ w → (k.bar v).2.2 = (k.bar w).2.2 →
    (k.bar v).2.1 < (k.bar w).1 ∨ (k.bar w).2.1 < (k.bar v).1 := by decide +kernel

set_option synthInstance.maxSize 5000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The column of an edge reaches both ends and no other vertex between them. -/
theorem visible : ∀ k : TK, ∀ e ∈ k.edges, ((k.bar e.1).1 ≤ e.2.2 ∧ e.2.2 ≤ (k.bar e.1).2.1) ∧
    ((k.bar e.2.1).1 ≤ e.2.2 ∧ e.2.2 ≤ (k.bar e.2.1).2.1) ∧ (k.bar e.1).2.2 ≠ (k.bar e.2.1).2.2 ∧
      ∀ v < 13, v ≠ e.1 → v ≠ e.2.1 → (k.bar v).1 ≤ e.2.2 → e.2.2 ≤ (k.bar v).2.1 →
        (k.bar v).2.2 < min (k.bar e.1).2.2 (k.bar e.2.1).2.2 ∨ max (k.bar e.1).2.2 (k.bar e.2.1).2.2 < (k.bar v).2.2 := by
  decide +kernel

end Doors.Coloring
