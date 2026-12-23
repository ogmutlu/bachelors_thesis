import Doors.Coloring.Tile

/-!
# Grids of coloring tiles
-/

namespace Doors.Coloring

open Cslib.Complexity

section

variable (n m : ℕ) (K : ℕ → ℕ → TK)

/-- The number of the vertex `k < 11` of the tile in column `e` and row `w`. The numbers `0` and `1`
are the left and the bottom corner; the other corners belong to the next tiles. -/
def num (e w k : ℕ) : ℕ := 11 * ((n + 1) * e + w) + k

/-- The number of a name in a tile. -/
def glob (e w : ℕ) : ℕ → ℕ
  | 0 => num n e w 0 | 1 => num n e w 1 | 2 => num n (e + 1) w 0 | 3 => num n e (w + 1) 1 | v + 4 => num n e w (v + 2)

/-- The name of a vertex of a tile. -/
def nameOf (k : ℕ) : ℕ := if k < 2 then k else k + 2

/-- The bar of a vertex. All widths are multiplied by the number of rows, so that edges in different rows
have different columns. -/
def barAt (e w k : ℕ) : Bar :=
  ⟨(26 * e + ((K e w).bar (nameOf k)).1) * (n + 1), (26 * e + ((K e w).bar (nameOf k)).2.1) * (n + 1) + n,
    9 * w + ((K e w).bar (nameOf k)).2.2⟩

/-- The bar of a vertex, from its number. -/
def barOf (i : ℕ) : Bar := barAt n K (i / 11 / (n + 1)) (i / 11 % (n + 1)) (i % 11)

/-- The edges of a tile with their columns. -/
def tileEdges (e w : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (K e w).edges.map fun x => ((glob n e w x.1, glob n e w x.2.1), (26 * e + x.2.2) * (n + 1) + w)

/-- All edges with their columns. -/
def allEdges : List ((ℕ × ℕ) × ℕ) := (List.range m).flatMap fun e => (List.range n).flatMap fun w => tileEdges n K e w

/-- The number of vertices. -/
def count : ℕ := 11 * ((n + 1) * (m + 1))

/-- **The drawn graph of a grid.** -/
def gridGraph : DrawnGraph where
  graph := ⟨List.range (count n m), (allEdges n m K).map Prod.fst⟩
  bars := (List.range (count n m)).map (barOf n K)
  columns := (allEdges n m K).map Prod.snd

end

section

variable {n m : ℕ} {K : ℕ → ℕ → TK}

theorem num_div {e w k : ℕ} (hw : w ≤ n) (hk : k < 11) :
    num n e w k / 11 / (n + 1) = e ∧ num n e w k / 11 % (n + 1) = w ∧ num n e w k % 11 = k := by
  have h1 : num n e w k / 11 = (n + 1) * e + w := by unfold num; omega
  have h2 : num n e w k % 11 = k := by unfold num; omega
  rw [h1, h2]
  exact ⟨by rw [Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (Nat.lt_succ_of_le hw), Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hw)], rfl⟩

theorem num_inj {e w k e' w' k' : ℕ} (hw : w ≤ n) (hk : k < 11) (hw' : w' ≤ n) (hk' : k' < 11)
    (h : num n e w k = num n e' w' k') : e = e' ∧ w = w' ∧ k = k' := by
  obtain ⟨a1, a2, a3⟩ := num_div (e := e) hw hk
  obtain ⟨b1, b2, b3⟩ := num_div (e := e') hw' hk'
  rw [h] at a1 a2 a3
  exact ⟨a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3⟩

theorem barOf_num {e w k : ℕ} (hw : w ≤ n) (hk : k < 11) : barOf n K (num n e w k) = barAt n K e w k := by
  obtain ⟨a1, a2, a3⟩ := num_div (e := e) hw hk
  rw [barOf, a1, a2, a3]

theorem num_lt {e w k : ℕ} (he : e ≤ m) (hw : w ≤ n) (hk : k < 11) : num n e w k < count n m := by
  unfold num count
  have h1 : (n + 1) * e + (n + 1) ≤ (n + 1) * (m + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.succ_le_succ he)
  omega

theorem exists_num {i : ℕ} (h : i < count n m) : ∃ e w k, i = num n e w k ∧ e ≤ m ∧ w ≤ n ∧ k < 11 := by
  refine ⟨i / 11 / (n + 1), i / 11 % (n + 1), i % 11, ?_, ?_, Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos n)),
    Nat.mod_lt _ (by omega)⟩
  · unfold num; rw [Nat.div_add_mod, Nat.div_add_mod]
  · refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    unfold count at h; show i / 11 < (n + 1) * (m + 1); omega

theorem mem_allEdges {x : (ℕ × ℕ) × ℕ} : x ∈ allEdges n m K ↔ ∃ e < m, ∃ w < n, ∃ y ∈ (K e w).edges,
    x = ((glob n e w y.1, glob n e w y.2.1), (26 * e + y.2.2) * (n + 1) + w) := by
  simp only [allEdges, tileEdges, List.mem_flatMap, List.mem_range, List.mem_map, eq_comm]

/-- Every name has a number, with a place in the grid. -/
theorem glob_num {e w v : ℕ} (hv : v < 13) : ∃ e' w' k, glob n e w v = num n e' w' k ∧ k < 11 ∧
    ((e' = e ∧ w' = w ∧ nameOf k = v ∧ v ≠ 2 ∧ v ≠ 3) ∨ (v = 2 ∧ e' = e + 1 ∧ w' = w ∧ k = 0) ∨
      (v = 3 ∧ e' = e ∧ w' = w + 1 ∧ k = 1)) := by
  rcases v with _ | _ | _ | _ | v
  · exact ⟨e, w, 0, rfl, by omega, .inl ⟨rfl, rfl, rfl, by omega, by omega⟩⟩
  · exact ⟨e, w, 1, rfl, by omega, .inl ⟨rfl, rfl, rfl, by omega, by omega⟩⟩
  · exact ⟨_, _, 0, rfl, by omega, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨_, _, 1, rfl, by omega, .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  · refine ⟨e, w, v + 2, rfl, by omega, .inl ⟨rfl, rfl, ?_, by omega, by omega⟩⟩
    unfold nameOf; rw [ite_eq_right (by omega)]

theorem glob_lt {e w v : ℕ} (he : e < m) (hw : w < n) (hv : v < 13) : glob n e w v < count n m := by
  obtain ⟨e', w', k, h, hk, h' | h' | h'⟩ := glob_num (n := n) (e := e) (w := w) hv <;> rw [h] <;>
    exact num_lt (by omega) (by omega) hk

/-- The bar of a name lies as in the drawing of the tile. -/
theorem bar_glob {e w v : ℕ} (hw : w < n) (hv : v < 13) : barOf n K (glob n e w v) =
    ⟨(26 * e + ((K e w).bar v).1) * (n + 1), (26 * e + ((K e w).bar v).2.1) * (n + 1) + n, 9 * w + ((K e w).bar v).2.2⟩ := by
  obtain ⟨e', w', k, h, hk, ⟨h1, h2, h', -⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
    glob_num (n := n) (e := e) (w := w) hv
  · rw [h, barOf_num (by omega) hk, barAt, h', h1, h2]
  · rw [h, barOf_num (by omega) hk, barAt, h1, h2, h3, h4, show nameOf 0 = 0 from rfl, (corner_bars _).1,
      (corner_bars (K e w)).2.2.1]
    simp only [Bar.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · congr 1
    · congr 2
    · trivial
  · rw [h, barOf_num (by omega) hk, barAt, h1, h2, h3, h4, show nameOf 1 = 1 from rfl, (corner_bars _).2.1,
      (corner_bars (K e w)).2.2.2]
    simp only [Bar.mk.injEq]
    exact ⟨trivial, trivial, by omega⟩

theorem glob_inj {e w v v' : ℕ} (hw : w < n) (hv : v < 13) (hv' : v' < 13) (h : glob n e w v = glob n e w v') : v = v' := by
  obtain ⟨e1, w1, k, h1, hk, c⟩ := glob_num (n := n) (e := e) (w := w) hv
  obtain ⟨e2, w2, k', h2, hk', c'⟩ := glob_num (n := n) (e := e) (w := w) hv'
  rw [h1, h2] at h
  have b1 : w1 ≤ n := by omega
  have b2 : w2 ≤ n := by omega
  obtain ⟨rfl, rfl, rfl⟩ := num_inj b1 hk b2 hk' h
  rcases c with ⟨a, b, c, d⟩ | ⟨c, a, b, d⟩ | ⟨c, a, b, d⟩ <;> rcases c' with ⟨a', b', c', d'⟩ | ⟨c', a', b', d'⟩ | ⟨c', a', b', d'⟩ <;>
    omega

/-- The ranges of the bars of a tile. -/
theorem bar_range (k : TK) {j : ℕ} (hj : j < 11) : (k.bar (nameOf j)).1 ≤ (k.bar (nameOf j)).2.1 ∧
    (k.bar (nameOf j)).2.1 < 52 ∧ (k.bar (nameOf j)).2.2 < 9 ∧ ((j = 0 ∧ k.bar (nameOf j) = (21, 34, 6)) ∨
      (j = 1 ∧ k.bar (nameOf j) = (29, 50, 0)) ∨ (2 ≤ j ∧ 26 ≤ (k.bar (nameOf j)).1 ∧ 0 < (k.bar (nameOf j)).2.2)) := by
  rcases j with _ | _ | j
  · rw [show nameOf 0 = 0 from rfl, (corner_bars k).1]; simp
  · rw [show nameOf (0 + 1) = 1 from rfl, (corner_bars k).2.1]; simp
  · have e : nameOf (j + 2) = j + 4 := by unfold nameOf; rw [ite_eq_right (by omega)]
    obtain ⟨h1, h2, h3, h4, h5⟩ := inner_bars k (j + 4) (by omega) (by omega)
    rw [e]
    exact ⟨h2, h3, h5, .inr (.inr ⟨by omega, h1, h4⟩)⟩

theorem nameOf_lt {k : ℕ} (hk : k < 11) : nameOf k < 13 ∧ nameOf k ≠ 2 ∧ nameOf k ≠ 3 := by
  unfold nameOf; split <;> omega

theorem nameOf_inj {k k' : ℕ} (h : nameOf k = nameOf k') : k = k' := by
  unfold nameOf at h; split at h <;> split at h <;> omega

theorem scaled {a b w : ℕ} (hw : w ≤ n) : (a * (n + 1) ≤ b * (n + 1) + w ↔ a ≤ b) ∧
    (b * (n + 1) + w ≤ a * (n + 1) + n ↔ b ≤ a) := by
  constructor
  · constructor
    · intro h
      by_contra hc
      have : (b + 1) * (n + 1) ≤ a * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    · intro h; exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)
  · constructor
    · intro h
      by_contra hc
      have : (a + 1) * (n + 1) ≤ b * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    · intro h; have := Nat.mul_le_mul_right (n + 1) h; omega

theorem apart {a b : ℕ} (h : a < b) : a * (n + 1) + n < b * (n + 1) := by
  have : (a + 1) * (n + 1) ≤ b * (n + 1) := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this; omega

/-- Bars at the same height are disjoint. -/
theorem barAt_apart {e w k e' w' k' : ℕ} (hk : k < 11) (hk' : k' < 11) (hne : ¬ (e = e' ∧ w = w' ∧ k = k'))
    (h : (barAt n K e w k).height = (barAt n K e' w' k').height) :
    (barAt n K e w k).right < (barAt n K e' w' k').left ∨ (barAt n K e' w' k').right < (barAt n K e w k).left := by
  obtain ⟨a1, a2, a3, a4⟩ := bar_range (K e w) hk
  obtain ⟨b1, b2, b3, b4⟩ := bar_range (K e' w') hk'
  simp only [barAt] at h ⊢
  have hw : w = w' := by omega
  subst hw
  have hh : ((K e w).bar (nameOf k)).2.2 = ((K e' w).bar (nameOf k')).2.2 := by omega
  -- the bar of an inner vertex at the height of the corners does not reach the right corner
  have far : ∀ {e e' k k' : ℕ}, k < 11 → k' < 11 → ((K e w).bar (nameOf k)).2.2 = ((K e' w).bar (nameOf k')).2.2 →
      e < e' → 26 * e + ((K e w).bar (nameOf k)).2.1 < 26 * e' + ((K e' w).bar (nameOf k')).1 := by
    intro e e' k k' hk hk' hh hlt
    obtain ⟨a1, a2, a3, a4⟩ := bar_range (K e w) hk
    obtain ⟨b1, b2, b3, b4⟩ := bar_range (K e' w) hk'
    rcases b4 with ⟨-, b4⟩ | ⟨-, b4⟩ | ⟨-, b4, -⟩
    · rw [b4] at hh ⊢
      have := bars_apart (K e w) (nameOf k) (nameOf_lt hk).1 2 (by omega) (nameOf_lt hk).2.1 (by
        rw [(corner_bars _).2.2.1]; exact hh)
      rw [(corner_bars _).2.2.1] at this
      simp only at this ⊢
      omega
    · rw [b4]; simp only; omega
    · omega
  rcases lt_trichotomy e e' with hlt | rfl | hlt
  · exact .inl (apart (far hk hk' hh hlt))
  · have hkk : nameOf k ≠ nameOf k' := fun e1 => hne ⟨rfl, rfl, nameOf_inj e1⟩
    rcases bars_apart (K e w) _ (nameOf_lt hk).1 _ (nameOf_lt hk').1 hkk hh with h1 | h1
    · exact .inl (apart (by omega))
    · exact .inr (apart (by omega))
  · exact .inr (apart (far hk' hk hh.symm hlt))

/-- Looking up a bar. -/
theorem gridGraph_bar {v : ℕ} (hv : v < count n m) : (gridGraph n m K).bar v = barOf n K v := by
  have h1 : (List.range (count n m)).idxOf v = v := by
    have := (List.nodup_range (n := count n m)).idxOf_getElem v (by simpa using hv)
    simpa using this
  rw [DrawnGraph.bar]
  simp only [gridGraph, h1]
  rw [List.getD_eq_getElem _ _ (by simpa using hv)]
  simp

/-- The columns of all edges are different. -/
theorem columns_nodup : ((allEdges n m K).map Prod.snd).Nodup := by
  have col : ∀ {e w : ℕ} {x : (ℕ × ℕ) × ℕ}, w < n → x ∈ tileEdges n K e w → x.2 % (n + 1) = w ∧
      x.2 / (n + 1) / 26 = e + 1 := by
    intro e w x hw hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, -, -, h1, h2⟩ := edges_lt _ y hy
    simp only
    have q : w < n + 1 := by omega
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q, Nat.mul_add_div (by omega : n + 1 > 0),
      Nat.div_eq_of_lt q]
    exact ⟨rfl, by omega⟩
  rw [allEdges, List.map_flatMap]
  refine List.nodup_flatMap.2 ⟨fun e _ => ?_, List.nodup_range.imp fun {e e'} hne x h1 h2 => ?_⟩
  · rw [List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨fun w _ => ?_, List.nodup_range.imp_of_mem fun {w w'} hw hw' hne x h1 h2 => ?_⟩
    · rw [tileEdges, List.map_map]
      have e1 : (Prod.snd ∘ fun x : ℕ × ℕ × ℕ => ((glob n e w x.1, glob n e w x.2.1), (26 * e + x.2.2) * (n + 1) + w)) =
          (fun c => (26 * e + c) * (n + 1) + w) ∘ fun x : ℕ × ℕ × ℕ => x.2.2 := rfl
      rw [e1, ← List.map_map]
      refine (columns_ne _).map fun a b hab => ?_
      have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) (Nat.add_right_cancel hab)
      omega
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
      obtain ⟨y', hy', e2⟩ := List.mem_map.1 h2
      have a := (col (List.mem_range.1 hw) hy).1
      have b := (col (List.mem_range.1 hw') hy').1
      rw [e2] at b
      exact hne (a.symm.trans b)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
    obtain ⟨y', hy', e2⟩ := List.mem_map.1 h2
    obtain ⟨w, hw, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨w', hw', hy'⟩ := List.mem_flatMap.1 hy'
    have a := (col (List.mem_range.1 hw) hy).2
    have b := (col (List.mem_range.1 hw') hy').2
    rw [e2] at b
    exact hne (Nat.succ_injective (a.symm.trans b))

/-- **The drawing is correct.** -/
theorem gridGraph_isVisibilityDrawing : (gridGraph n m K).IsVisibilityDrawing := by
  refine ⟨List.nodup_range, by simp [gridGraph], by simp [gridGraph], ?_, ?_, ?_, columns_nodup, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e, he, w, hw, z, hz, rfl⟩ := mem_allEdges.1 hy
    obtain ⟨h1, h2, h3, -⟩ := edges_lt _ z hz
    exact ⟨List.mem_range.2 (glob_lt he hw h1), List.mem_range.2 (glob_lt he hw h2), fun h => h3 (glob_inj hw h1 h2 h)⟩
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    obtain ⟨e, w, k, rfl, he, hw, hk⟩ := exists_num (List.mem_range.1 hi)
    rw [barOf_num hw hk]
    have := (bar_range (K e w) hk).1
    exact ((scaled (le_refl n)).2.2 (by omega : 26 * e + ((K e w).bar (nameOf k)).1 ≤ _)).trans' (Nat.le_add_right _ _)
  · refine List.pairwise_map.2 (List.nodup_range.imp_of_mem fun {i j} hi hj hij h => ?_)
    obtain ⟨e, w, k, rfl, he, hw, hk⟩ := exists_num (List.mem_range.1 hi)
    obtain ⟨e', w', k', rfl, he', hw', hk'⟩ := exists_num (List.mem_range.1 hj)
    rw [barOf_num hw hk, barOf_num hw' hk'] at h ⊢
    exact barAt_apart hk hk' (by rintro ⟨rfl, rfl, rfl⟩; exact hij rfl) h
  · intro i hi
    have hi' : i < (allEdges n m K).length := by simpa [gridGraph] using hi
    have e1 : (gridGraph n m K).graph.edges[i] = (allEdges n m K)[i].1 := by simp [gridGraph]
    have e2 : (gridGraph n m K).columns.getD i 0 = (allEdges n m K)[i].2 := by
      simp only [gridGraph]; rw [List.getD_eq_getElem _ _ (by simpa using hi')]; simp
    obtain ⟨e, he, w, hw, z, hz, h⟩ := mem_allEdges.1 (List.getElem_mem hi')
    simp only [e1, e2, h]
    obtain ⟨l1, l2, l3, l4, l5⟩ := edges_lt _ z hz
    obtain ⟨v1, v2, v3, v4⟩ := visible _ z hz
    rw [gridGraph_bar (glob_lt he hw l1), gridGraph_bar (glob_lt he hw l2), bar_glob hw l1, bar_glob hw l2]
    simp only
    have sc := fun a b => scaled (n := n) (a := a) (b := b) hw.le
    refine ⟨⟨(sc _ _).1.2 (by omega), (sc _ _).2.2 (by omega)⟩, ⟨(sc _ _).1.2 (by omega), (sc _ _).2.2 (by omega)⟩, by omega, ?_⟩
    intro v hv n1 n2 h1 h2
    have hv' := List.mem_range.1 hv
    -- a vertex with a name in this tile
    have named : ∀ x < 13, v = glob n e w x → (barOf n K v).left ≤ (26 * e + z.2.2) * (n + 1) + w →
        (26 * e + z.2.2) * (n + 1) + w ≤ (barOf n K v).right →
          (barOf n K v).height < min (9 * w + ((K e w).bar z.1).2.2) (9 * w + ((K e w).bar z.2.1).2.2) ∨
            max (9 * w + ((K e w).bar z.1).2.2) (9 * w + ((K e w).bar z.2.1).2.2) < (barOf n K v).height := by
      rintro x hx rfl
      rw [bar_glob hw hx]
      intro q1 q2
      have q1 := (sc _ _).1.1 q1
      have q2 := (sc _ _).2.1 q2
      have := v4 x hx (by rintro rfl; exact n1 rfl) (by rintro rfl; exact n2 rfl) (by omega) (by omega)
      simp only [lt_min_iff, max_lt_iff] at this ⊢
      omega
    rw [gridGraph_bar hv'] at h1 h2 ⊢
    obtain ⟨e', w', k, rfl, he', hw', hk⟩ := exists_num hv'
    have hb := bar_range (K e' w') hk
    have hz1 : ((K e w).bar z.1).2.2 ≤ 9 ∧ ((K e w).bar z.2.1).2.2 ≤ 9 := by
      have : ∀ x < 13, ((K e w).bar x).2.2 ≤ 9 := by
        intro x hx
        rcases Nat.lt_or_ge x 4 with h4 | h4
        · obtain ⟨c0, c1, c2, c3⟩ := corner_bars (K e w)
          interval_cases x
          · rw [c0]; decide
          · rw [c1]; decide
          · rw [c2]; decide
          · rw [c3]
        · exact (inner_bars _ x hx h4).2.2.2.2.le
      exact ⟨this _ l1, this _ l2⟩
    have j1 := h1
    have j2 := h2
    rw [barOf_num hw' hk] at h1 h2
    simp only [barAt] at h1 h2
    have g1 := (sc _ _).1.1 h1
    have g2 := (sc _ _).2.1 h2
    clear h1 h2
    rcases lt_trichotomy w' w with hlt | rfl | hlt
    · left; rw [barOf_num hw' hk]; simp only [barAt, lt_min_iff]; omega
    · -- the same row
      by_cases hee : e' = e
      · subst hee
        obtain ⟨p1, p2, p3⟩ := nameOf_lt hk
        refine named (nameOf k) p1 ?_ j1 j2
        obtain ⟨e3, w3, k3, q1, -, ⟨rfl, rfl, q2, -⟩ | ⟨q2, -⟩ | ⟨q2, -⟩⟩ := glob_num (n := n) (e := e') (w := w') p1
        · rw [q1, nameOf_inj q2]
        · exact absurd q2 p2
        · exact absurd q2 p3
      · obtain ⟨-, b2, -, ⟨rfl, b4⟩ | ⟨rfl, b4⟩ | ⟨-, b4, -⟩⟩ := hb
        · rw [b4] at g1 g2
          simp only at g1 g2
          obtain rfl : e' = e + 1 := by omega
          exact named 2 (by omega) rfl j1 j2
        · rw [b4] at g1 g2; simp only at g1 g2; omega
        · omega
    · obtain ⟨-, b2, -, b4⟩ := hb
      by_cases hww : w' = w + 1 ∧ k = 1
      · obtain ⟨rfl, rfl⟩ := hww
        rcases b4 with ⟨b4, -⟩ | ⟨-, b4⟩ | ⟨b4, -⟩
        · omega
        · rw [b4] at g1 g2; simp only at g1 g2
          obtain rfl : e' = e := by omega
          exact named 3 (by omega) rfl j1 j2
        · omega
      · right; rw [barOf_num hw' hk]; simp only [barAt, max_lt_iff]
        rcases b4 with ⟨-, b4⟩ | ⟨b5, b4⟩ | ⟨-, -, b4⟩
        · rw [b4]; simp only; omega
        · have : w' ≠ w + 1 := fun h => hww ⟨h, b5⟩
          rw [b4]; simp only; omega
        · omega

/-! ### Colorings -/

theorem gridGraph_colorable_iff : (gridGraph n m K).graph ∈ ThreeColoring ↔ ∃ c : ℕ → ℕ, (∀ v < count n m, c v < 3) ∧
    ∀ e < m, ∀ w < n, ∀ x ∈ (K e w).edges, c (glob n e w x.1) ≠ c (glob n e w x.2.1) := by
  have mem : ∀ {u v : ℕ}, (u, v) ∈ (gridGraph n m K).graph.edges ↔ ∃ e < m, ∃ w < n, ∃ x ∈ (K e w).edges,
      u = glob n e w x.1 ∧ v = glob n e w x.2.1 := by
    intro u v
    simp only [gridGraph, List.mem_map]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨e, he, w, hw, x, hx, rfl⟩ := mem_allEdges.1 hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨e, he, w, hw, x, hx, rfl, rfl⟩
    · rintro ⟨e, he, w, hw, x, hx, rfl, rfl⟩
      exact ⟨_, mem_allEdges.2 ⟨e, he, w, hw, x, hx, rfl⟩, rfl⟩
  rw [mem_KColoring_iff]
  refine exists_congr fun c => and_congr (by simp [gridGraph]) ?_
  constructor
  · intro h e he w hw x hx
    obtain ⟨h1, h2, h3, -⟩ := edges_lt _ x hx
    exact h _ (List.mem_range.2 (glob_lt he hw h1)) _ (List.mem_range.2 (glob_lt he hw h2))
      (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨fun e1 => h3 (glob_inj hw h1 h2 e1), .inl (mem.2 ⟨e, he, w, hw, x, hx, rfl, rfl⟩)⟩)
  · intro h u _ v _ hadj
    rcases (Cslib.Complexity.Graph.toSimpleGraph_adj.1 hadj).2 with h1 | h1
    · obtain ⟨e, he, w, hw, x, hx, rfl, rfl⟩ := mem.1 h1
      exact h e he w hw x hx
    · obtain ⟨e, he, w, hw, x, hx, rfl, rfl⟩ := mem.1 h1
      exact (h e he w hw x hx).symm

/-- **Colorings of a grid** are given by the colors of its rows and of the bottom corners. -/
theorem gridGraph_iff : (gridGraph n m K).graph ∈ ThreeColoring ↔ ∃ (h : ℕ → ℕ) (b : ℕ → ℕ → ℕ), (∀ w ≤ n, h w < 3) ∧
    (∀ e ≤ m, ∀ w ≤ n, b e w < 3) ∧ ∀ e < m, ∀ w < n, (K e w).rel (h w) (b e w) (h w) (b e (w + 1)) = true := by
  rw [gridGraph_colorable_iff]
  constructor
  · rintro ⟨c, h1, h2⟩
    have loc : ∀ e < m, ∀ w < n, (K e w).rel (c (num n e w 0)) (c (num n e w 1)) (c (num n (e + 1) w 0))
        (c (num n e (w + 1) 1)) = true := by
      intro e he w hw
      let f : ℕ → ℕ := fun v => if v < 13 then c (glob n e w v) else 0
      have fv : ∀ v < 13, f v = c (glob n e w v) := fun v hv => ite_eq_left hv
      have := corners (K e w) (f := f) (fun v => by
        by_cases hv : v < 13
        · rw [fv v hv]; exact h1 _ (glob_lt he hw hv)
        · show (if v < 13 then _ else 0) < 3
          rw [ite_eq_right hv]; omega) (fun x hx => by
        obtain ⟨l1, l2, -⟩ := edges_lt _ x hx
        rw [fv _ l1, fv _ l2]; exact h2 e he w hw x hx)
      exact this
    have row : ∀ e ≤ m, ∀ w < n, c (num n e w 0) = c (num n 0 w 0) := by
      intro e
      induction e with
      | zero => intros; rfl
      | succ e ih =>
        intro he w hw
        have := loc e (by omega) w hw
        simp only [TK.rel, Bool.and_eq_true, decide_eq_true_eq] at this
        rw [← this.1]; exact ih (by omega) w hw
    refine ⟨fun w => c (num n 0 w 0), fun e w => c (num n e w 1), fun w hw => h1 _ (num_lt (Nat.zero_le _) hw (by omega)),
      fun e he w hw => h1 _ (num_lt he hw (by omega)), fun e he w hw => ?_⟩
    have := loc e he w hw
    rwa [row e he.le w hw, row (e + 1) he w hw] at this
  · rintro ⟨h, b, h1, h2, h3⟩
    let col : ℕ → ℕ → ℕ → ℕ := fun e w k => (K e w).color (h w) (b e w) (b e w) (nameOf k)
    have get : ∀ e w k, w ≤ n → k < 11 → (fun i => col (i / 11 / (n + 1)) (i / 11 % (n + 1)) (i % 11)) (num n e w k) =
        col e w k := by
      intro e w k hw hk
      obtain ⟨a1, a2, a3⟩ := num_div (e := e) hw hk
      simp only [a1, a2, a3]
    refine ⟨fun i => col (i / 11 / (n + 1)) (i / 11 % (n + 1)) (i % 11), fun v hv => ?_, fun e he w hw x hx => ?_⟩
    · obtain ⟨e, w, k, rfl, he, hw, hk⟩ := exists_num hv
      rw [get e w k hw hk]
      exact color_lt _ _ (h1 w hw) _ (h2 e he w hw) _ (h2 e he w hw) _ (nameOf_lt hk).1
    · -- the color of a name in the tile
      have named : ∀ v < 13, (fun i => col (i / 11 / (n + 1)) (i / 11 % (n + 1)) (i % 11)) (glob n e w v) =
          (K e w).color (h w) (b e w) (b e (w + 1)) v := by
        intro v hv
        obtain ⟨e', w', k, q, hk, ⟨q1, q2, q3, q4, q5⟩ | ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩⟩ :=
          glob_num (n := n) (e := e) (w := w) hv
        · rw [q, get _ _ _ (by omega) hk, q1, q2]
          simp only [col, q3, TK.color, ite_eq_right q5]
        · rw [q, get _ _ _ (by omega) hk, q1, q2, q3, q4]; rfl
        · rw [q, get _ _ _ (by omega) hk, q1, q2, q3, q4]; rfl
      obtain ⟨l1, l2, -⟩ := edges_lt _ x hx
      rw [named _ l1, named _ l2]
      exact color_ne _ _ (h1 w hw.le) _ (h2 e he.le w hw.le) _ (h2 e he.le (w + 1) hw) (h3 e he w hw) x hx

end

end Doors.Coloring
