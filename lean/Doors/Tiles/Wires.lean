import Doors.Tiles.World

/-!
# Wires made of tiles

A wire is a path of neighbouring tiles, and wires meet at most at their ends. In every tile inside a
wire, the two ports may not both open into the tile. So a wire transports the opening direction from
one end to the other (`push_through`), and the directions of all ports can be chosen by giving one
direction per wire (`directions_iff`).
-/

namespace Doors.Tiles

/-- `x` and `y` are consecutive entries of the list. -/
def Adj (l : List (ℕ × ℕ)) (x y : ℕ × ℕ) : Prop := ∃ j, l[j]? = some x ∧ l[j + 1]? = some y

/-- `x` is the first or the last entry of the list. -/
def IsEnd (l : List (ℕ × ℕ)) (x : ℕ × ℕ) : Prop := l[0]? = some x ∨ l[l.length - 1]? = some x

/-- Paths of neighbouring tiles that meet at most at their ends. -/
structure Wires {m : ℕ} (path : Fin m → List (ℕ × ℕ)) : Prop where
  nodup : ∀ i, (path i).Nodup
  long : ∀ i, 3 ≤ (path i).length
  unit : ∀ i x y, Adj (path i) x y → ∃ s, Next x s y
  meet : ∀ i j x, i ≠ j → x ∈ path i → x ∈ path j → IsEnd (path i) x

theorem idx_unique {l : List (ℕ × ℕ)} (hl : l.Nodup) {j k : ℕ} {x : ℕ × ℕ} (hj : l[j]? = some x)
    (hk : l[k]? = some x) : j = k := by
  obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.1 hj
  obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.1 hk
  exact (List.Nodup.getElem_inj_iff hl).1 (h1'.trans h2'.symm)

theorem idx_lt {l : List (ℕ × ℕ)} {j : ℕ} {x : ℕ × ℕ} (hj : l[j]? = some x) : j < l.length :=
  (List.getElem?_eq_some_iff.1 hj).1

theorem Adj.mem {l : List (ℕ × ℕ)} {x y : ℕ × ℕ} (h : Adj l x y) : x ∈ l ∧ y ∈ l :=
  let ⟨_, h1, h2⟩ := h
  ⟨List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩

theorem Next.side_unique {x y : ℕ × ℕ} {s t : Side} (h : Next x s y) (h' : Next x t y) : s = t := by
  cases s <;> cases t <;> simp only [Next] at h h' <;> first | rfl | (exfalso; omega)

namespace Wires

variable {m : ℕ} {path : Fin m → List (ℕ × ℕ)} (W : Wires path)
include W

theorem not_end {i : Fin m} {j : ℕ} {x : ℕ × ℕ} (hj : (path i)[j]? = some x) (h0 : 0 < j)
    (h1 : j + 1 < (path i).length) : ¬ IsEnd (path i) x := by
  rintro (h | h)
  · exact h0.ne' (idx_unique (W.nodup i) hj h)
  · have := idx_unique (W.nodup i) hj h; omega

/-- Neighbouring tiles are joined by at most one wire. -/
theorem wire_unique {i j : Fin m} {x y : ℕ × ℕ} (h : Adj (path i) x y ∨ Adj (path i) y x)
    (h' : Adj (path j) x y ∨ Adj (path j) y x) : i = j := by
  by_contra hij
  have hm : x ∈ path i ∧ y ∈ path i := h.elim Adj.mem fun h => h.mem.symm
  have hm' : x ∈ path j ∧ y ∈ path j := h'.elim Adj.mem fun h => h.mem.symm
  have e1 := W.meet i j x hij hm.1 hm'.1
  have e2 := W.meet i j y hij hm.2 hm'.2
  have hl := W.long i
  -- two consecutive entries cannot both be ends of a list with three entries
  have key {x y : ℕ × ℕ} (h : Adj (path i) x y) (e1 : IsEnd (path i) x) (e2 : IsEnd (path i) y) :
      False := by
    obtain ⟨k, h1, h2⟩ := h
    have := idx_lt h2
    by_cases hk : 0 < k
    · exact W.not_end h1 hk this e1
    · exact W.not_end h2 (by omega) (by omega) e2
  exact h.elim (fun h => key h e1 e2) fun h => key h e2 e1

/-- A wire does not go through the same two tiles in both directions. -/
theorem adj_asymm {i : Fin m} {x y : ℕ × ℕ} (h : Adj (path i) x y) (h' : Adj (path i) y x) :
    False := by
  obtain ⟨j, h1, h2⟩ := h
  obtain ⟨k, h3, h4⟩ := h'
  have a := idx_unique (W.nodup i) h1 h4
  have b := idx_unique (W.nodup i) h2 h3
  omega

end Wires

/-- The tile `x` has a port at the side `s` if a wire passes there. -/
def HasPort {m : ℕ} (path : Fin m → List (ℕ × ℕ)) (x : ℕ × ℕ) (s : Side) : Prop :=
  ∃ i y, Next x s y ∧ (Adj (path i) x y ∨ Adj (path i) y x)

/-- The tile `x` lies inside a wire. -/
def Inside {m : ℕ} (path : Fin m → List (ℕ × ℕ)) (x : ℕ × ℕ) : Prop :=
  ∃ i j, (path i)[j]? = some x ∧ 0 < j ∧ j + 1 < (path i).length

/-- The port at the side `s` of `x` opens into `x`, if every wire `i` has one common direction:
towards its first tile if `c i = true`, and towards its last tile otherwise. -/
def Points {m : ℕ} (path : Fin m → List (ℕ × ℕ)) (c : Fin m → Bool) (x : ℕ × ℕ) (s : Side) : Prop :=
  ∃ i y, Next x s y ∧ ((c i = true ∧ Adj (path i) x y) ∨ (c i = false ∧ Adj (path i) y x))

namespace Wires

variable {m : ℕ} {path : Fin m → List (ℕ × ℕ)} (W : Wires path)
include W

theorem points_first {c : Fin m → Bool} {i : Fin m} {x y : ℕ × ℕ} {s : Side} (hs : Next x s y)
    (h : Adj (path i) x y) : Points path c x s ↔ c i = true := by
  constructor
  · rintro ⟨i', y', hs', h'⟩
    obtain rfl := hs.unique hs'
    obtain rfl := W.wire_unique (.inl h) (h'.imp And.right And.right)
    exact h'.elim And.left fun h' => (W.adj_asymm h h'.2).elim
  · exact fun hc => ⟨i, y, hs, .inl ⟨hc, h⟩⟩

theorem points_last {c : Fin m → Bool} {i : Fin m} {x y : ℕ × ℕ} {s : Side} (hs : Next x s y)
    (h : Adj (path i) y x) : Points path c x s ↔ c i = false := by
  constructor
  · rintro ⟨i', y', hs', h'⟩
    obtain rfl := hs.unique hs'
    obtain rfl := W.wire_unique (.inr h) (h'.imp And.right And.right)
    exact h'.elim (fun h' => (W.adj_asymm h'.2 h).elim) And.left
  · exact fun hc => ⟨i, y, hs, .inr ⟨hc, h⟩⟩

/-- One direction per wire gives consistent directions of the ports. -/
theorem points_next {c : Fin m → Bool} {x y : ℕ × ℕ} {s : Side} (hs : Next x s y)
    (hp : HasPort path x s) : Points path c x s ↔ ¬ Points path c y s.opp := by
  obtain ⟨i, y', hs', h⟩ := hp
  obtain rfl := hs.unique hs'
  rcases h with h | h
  · rw [W.points_first hs h, W.points_last hs.symm h]; simp
  · rw [W.points_last hs h, W.points_first hs.symm h]; simp

/-- The two ports of a tile inside a wire. -/
theorem inside_ports {i : Fin m} {j : ℕ} {x : ℕ × ℕ} (hj : (path i)[j]? = some x) (h0 : 0 < j)
    (h1 : j + 1 < (path i).length) : ∃ (s t : Side) (y z : ℕ × ℕ), s ≠ t ∧ Next x s y ∧ Next x t z ∧
      (path i)[j - 1]? = some y ∧ (path i)[j + 1]? = some z ∧
        ∀ r, HasPort path x r ↔ r = s ∨ r = t := by
  obtain ⟨y, hy⟩ : ∃ y, (path i)[j - 1]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨z, hz⟩ : ∃ z, (path i)[j + 1]? = some z := ⟨_, List.getElem?_eq_getElem h1⟩
  have hyx : Adj (path i) y x := ⟨j - 1, hy, by rwa [Nat.sub_add_cancel h0]⟩
  have hxz : Adj (path i) x z := ⟨j, hj, hz⟩
  obtain ⟨s', hs'⟩ := W.unit i y x hyx
  obtain ⟨t, ht⟩ := W.unit i x z hxz
  refine ⟨s'.opp, t, y, z, ?_, hs'.symm, ht, hy, hz, fun r => ⟨?_, ?_⟩⟩
  · intro h
    have : y = z := hs'.symm.unique (h ▸ ht)
    have := idx_unique (W.nodup i) hy (this ▸ hz)
    omega
  · rintro ⟨i', w, hw, h⟩
    have hxi' : x ∈ path i' := h.elim (fun h => h.mem.1) fun h => h.mem.2
    obtain rfl : i = i' := by
      by_contra hii
      exact W.not_end hj h0 h1 (W.meet i i' x hii (List.mem_of_getElem? hj) hxi')
    rcases h with ⟨k, h2, h3⟩ | ⟨k, h2, h3⟩
    · obtain rfl := idx_unique (W.nodup i) hj h2
      obtain rfl : z = w := Option.some.inj (hz.symm.trans h3)
      exact .inr (hw.side_unique ht)
    · have := idx_unique (W.nodup i) hj h3
      obtain rfl : k = j - 1 := by omega
      obtain rfl : y = w := Option.some.inj (hy.symm.trans h2)
      exact .inl (hw.side_unique hs'.symm)
  · rintro (rfl | rfl)
    · exact ⟨i, y, hs'.symm, .inr hyx⟩
    · exact ⟨i, z, ht, .inl hxz⟩

/-- Along a wire, a door that opens away from the first tile pushes all other doors. -/
theorem push_through {S : ℕ × ℕ → Side → Prop}
    (hS : ∀ x s y, Next x s y → HasPort path x s → (S x s ↔ ¬ S y s.opp))
    (hin : ∀ x, Inside path x → ∃ s, HasPort path x s ∧ ¬ S x s) {i : Fin m} {x y : ℕ × ℕ} {s : Side}
    (hx : (path i)[0]? = some x) (hy : (path i)[1]? = some y) (hs : Next x s y) (h : ¬ S x s) :
    ∀ j x' y' t, (path i)[j]? = some x' → (path i)[j + 1]? = some y' → Next x' t y' →
      S y' t.opp := by
  have step {x' y' : ℕ × ℕ} {t : Side} {j : ℕ} (h1 : (path i)[j]? = some x')
      (h2 : (path i)[j + 1]? = some y') (ht : Next x' t y') (h : ¬ S x' t) : S y' t.opp := by
    by_contra hn
    exact h ((hS x' t y' ht ⟨i, y', ht, .inl ⟨j, h1, h2⟩⟩).2 hn)
  have main : ∀ j x' y' t, (path i)[j]? = some x' → (path i)[j + 1]? = some y' → Next x' t y' →
      ¬ S x' t := by
    intro j
    induction j with
    | zero =>
      intro x' y' t h1 h2 ht
      obtain rfl : x = x' := Option.some.inj (hx.symm.trans h1)
      obtain rfl : y = y' := Option.some.inj (hy.symm.trans h2)
      rwa [ht.side_unique hs]
    | succ j ih =>
      intro x' y' t h1 h2 ht
      have hlt := idx_lt h2
      obtain ⟨a, b, z, w, hab, ha, hb, hz, hw, hports⟩ := W.inside_ports h1 (by omega) hlt
      rw [Nat.add_sub_cancel] at hz
      have hprev := step hz h1 ha.symm (ih z x' _ hz h1 ha.symm)
      obtain rfl : y' = w := Option.some.inj (h2.symm.trans hw)
      obtain rfl := ht.side_unique hb
      obtain ⟨r, hr, hr'⟩ := hin x' ⟨i, j + 1, h1, by omega, hlt⟩
      rcases (hports r).1 hr with rfl | rfl
      · have hoo : r.opp.opp = r := by cases r <;> rfl
        rw [hoo] at hprev
        exact (hr' hprev).elim
      · exact hr'
  exact fun j x' y' t h1 h2 ht => step h1 h2 ht (main j x' y' t h1 h2 ht)

/-- **Wires transport one direction each.** Consistent directions of all ports, such that no tile
inside a wire has both ports open into it, exist if and only if there is one direction per wire that
satisfies the conditions `C` of the other tiles. The conditions must survive turning ports away. -/
theorem directions_iff {C : ℕ × ℕ → (Side → Prop) → Prop}
    (hC : ∀ x (P Q : Side → Prop), (∀ s, HasPort path x s → P s → Q s) → C x Q → C x P) :
    (∃ S : ℕ × ℕ → Side → Prop, (∀ x s y, Next x s y → HasPort path x s → (S x s ↔ ¬ S y s.opp)) ∧
      (∀ x, Inside path x → ∃ s, HasPort path x s ∧ ¬ S x s) ∧ ∀ x, ¬ Inside path x → C x (S x)) ↔
    ∃ c : Fin m → Bool, ∀ x, ¬ Inside path x → C x (Points path c x) := by
  classical
  constructor
  · rintro ⟨S, hS, hin, h⟩
    -- the direction of a wire is the direction of its first door
    refine ⟨fun i => decide (∀ x y s, (path i)[0]? = some x → (path i)[1]? = some y → Next x s y →
      S x s), fun x hx => hC x _ _ ?_ (h x hx)⟩
    rintro s - ⟨i, y, hs, ⟨hc, j, h1, h2⟩ | ⟨hc, j, h1, h2⟩⟩
    · have hlt := idx_lt h2
      obtain rfl : j = 0 := by
        by_contra hj
        exact hx ⟨i, j, h1, by omega, hlt⟩
      exact of_decide_eq_true hc x y s h1 h2 hs
    · have hc := of_decide_eq_false hc
      push Not at hc
      obtain ⟨x₀, y₀, s₀, h3, h4, h5, h6⟩ := hc
      have := W.push_through hS hin h3 h4 h5 h6 j y x _ h1 h2 hs.symm
      have hoo : s.opp.opp = s := by cases s <;> rfl
      rwa [hoo] at this
  · rintro ⟨c, h⟩
    refine ⟨Points path c, fun x s y hs hp => W.points_next hs hp, ?_, h⟩
    rintro x ⟨i, j, hj, h0, h1⟩
    obtain ⟨s, t, y, z, -, hs, ht, hy, hz, hports⟩ := W.inside_ports hj h0 h1
    cases hc : c i
    · refine ⟨t, (hports t).2 (.inr rfl), ?_⟩
      rw [W.points_first ht ⟨j, hj, hz⟩, hc]; simp
    · refine ⟨s, (hports s).2 (.inl rfl), ?_⟩
      rw [W.points_last hs ⟨j - 1, hy, by rwa [Nat.sub_add_cancel h0]⟩, hc]; simp

end Wires

end Doors.Tiles
