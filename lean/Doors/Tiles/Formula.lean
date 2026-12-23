import Doors.Tiles.Wires
import Doors.Library

/-!
# From wires to satisfying assignments

A wire for each literal occurrence leads from the tile of its variable to the tile of its clause.
If in every clause tile some door opens outwards, and in no variable tile a door of a positive and a
door of a negative occurrence both open into the tile, then the directions of the wires give a
satisfying assignment, and conversely.
-/

namespace Doors.Tiles

open Cslib.Logic.PL Cslib.Complexity

/-- Wires that lead from the tiles `vp v` of the variables to the tiles `cp c` of the clauses. -/
structure FormulaWires (φ : CNF ℕ) (path : Fin (occurrences φ).length → List (ℕ × ℕ))
    (vp cp : ℕ → ℕ × ℕ) : Prop extends Wires path where
  head : ∀ i, (path i)[0]? = some (vp (occurrences φ)[i].lit.1)
  last : ∀ i, (path i)[(path i).length - 1]? = some (cp (occurrences φ)[i].clause)
  vp_inj : ∀ i j : Fin (occurrences φ).length, vp (occurrences φ)[i].lit.1 = vp (occurrences φ)[j].lit.1 →
    (occurrences φ)[i].lit.1 = (occurrences φ)[j].lit.1
  vp_ne : ∀ i : Fin (occurrences φ).length, ∀ c < φ.length, vp (occurrences φ)[i].lit.1 ≠ cp c
  cp_mem : ∀ i : Fin (occurrences φ).length, ∀ c < φ.length, cp c ∈ path i → c = (occurrences φ)[i].clause

/-- The tile `x` has a port at the side `s` that belongs to a literal with the sign `b`. -/
def SignPort {φ : CNF ℕ} (path : Fin (occurrences φ).length → List (ℕ × ℕ)) (b : Bool) (x : ℕ × ℕ)
    (s : Side) : Prop :=
  ∃ (i : Fin (occurrences φ).length) (y : ℕ × ℕ), (occurrences φ)[i].lit.2 = b ∧ Next x s y ∧ (Adj (path i) x y ∨ Adj (path i) y x)

/-- The condition of a tile that does not lie inside a wire. -/
def EndOK {φ : CNF ℕ} (path : Fin (occurrences φ).length → List (ℕ × ℕ)) (cp : ℕ → ℕ × ℕ) (x : ℕ × ℕ)
    (P : Side → Prop) : Prop :=
  ((∃ c < φ.length, x = cp c) → ∃ s, HasPort path x s ∧ ¬ P s) ∧
    ((¬ ∃ c < φ.length, x = cp c) →
      ¬ ((∃ s, SignPort path true x s ∧ P s) ∧ ∃ s, SignPort path false x s ∧ P s))

theorem SignPort.hasPort {φ : CNF ℕ} {path : Fin (occurrences φ).length → List (ℕ × ℕ)} {b : Bool}
    {x : ℕ × ℕ} {s : Side} (h : SignPort path b x s) : HasPort path x s :=
  let ⟨i, y, _, h1, h2⟩ := h
  ⟨i, y, h1, h2⟩

theorem EndOK.mono {φ : CNF ℕ} {path : Fin (occurrences φ).length → List (ℕ × ℕ)} {cp : ℕ → ℕ × ℕ}
    {x : ℕ × ℕ} {P Q : Side → Prop} (h : ∀ s, HasPort path x s → P s → Q s)
    (hQ : EndOK path cp x Q) : EndOK path cp x P := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨s, h1, h2⟩ := hQ.1 hx
    exact ⟨s, h1, fun hp => h2 (h s h1 hp)⟩
  · rintro ⟨⟨s, h1, h2⟩, t, h3, h4⟩
    exact hQ.2 hx ⟨⟨s, h1, h s h1.hasPort h2⟩, t, h3, h t h3.hasPort h4⟩

namespace FormulaWires

variable {φ : CNF ℕ} {path : Fin (occurrences φ).length → List (ℕ × ℕ)} {vp cp : ℕ → ℕ × ℕ}
  (W : FormulaWires φ path vp cp)
include W

omit W in
theorem clause_lt (i : Fin (occurrences φ).length) : (occurrences φ)[i].clause < φ.length :=
  (mem_occurrences.1 (List.getElem_mem i.2)).1

theorem first_adj (i : Fin (occurrences φ).length) :
    ∃ y s, Adj (path i) (vp (occurrences φ)[i].lit.1) y ∧ Next (vp (occurrences φ)[i].lit.1) s y := by
  have hl := W.long i
  have h : Adj (path i) (vp (occurrences φ)[i].lit.1) ((path i)[1]'(by omega)) :=
    ⟨0, W.head i, List.getElem?_eq_getElem (by omega)⟩
  exact ⟨_, _, h, (W.unit i _ _ h).choose_spec⟩

theorem last_adj (i : Fin (occurrences φ).length) :
    ∃ y s, Adj (path i) y (cp (occurrences φ)[i].clause) ∧ Next (cp (occurrences φ)[i].clause) s y := by
  have hl := W.long i
  have h : Adj (path i) ((path i)[(path i).length - 2]'(by omega)) (cp (occurrences φ)[i].clause) :=
    ⟨(path i).length - 2, List.getElem?_eq_getElem (by omega), by
      rw [← W.last i]; congr 1; omega⟩
  exact ⟨_, _, h, (W.unit i _ _ h).choose_spec.symm⟩

/-- A wire enters the tile of a clause with its last segment. -/
theorem adj_clause {i : Fin (occurrences φ).length} {y : ℕ × ℕ}
    (h : Adj (path i) (cp (occurrences φ)[i].clause) y ∨ Adj (path i) y (cp (occurrences φ)[i].clause)) :
    Adj (path i) y (cp (occurrences φ)[i].clause) := by
  refine h.resolve_left ?_
  rintro ⟨j, h1, h2⟩
  have := idx_unique (W.nodup i) h1 (W.last i)
  have := idx_lt h2
  omega

/-- A wire leaves the tile of a variable with its first segment. -/
theorem adj_variable {i : Fin (occurrences φ).length} {y : ℕ × ℕ}
    (h : Adj (path i) (vp (occurrences φ)[i].lit.1) y ∨ Adj (path i) y (vp (occurrences φ)[i].lit.1)) :
    Adj (path i) (vp (occurrences φ)[i].lit.1) y := by
  refine h.resolve_right ?_
  rintro ⟨j, h1, h2⟩
  have := idx_unique (W.nodup i) h2 (W.head i)
  omega

theorem clause_not_inside {c : ℕ} (hc : c < φ.length) : ¬ Inside path (cp c) := by
  rintro ⟨i, j, h, h0, h1⟩
  obtain rfl := W.cp_mem i c hc (List.mem_of_getElem? h)
  exact W.not_end h h0 h1 (.inr (W.last i))

theorem variable_not_inside (i : Fin (occurrences φ).length) :
    ¬ Inside path (vp (occurrences φ)[i].lit.1) := by
  rintro ⟨j, k, h, h0, h1⟩
  by_cases hij : j = i
  · subst hij; exact W.not_end h h0 h1 (.inl (W.head j))
  · exact W.not_end h h0 h1 (W.meet j i _ hij (List.mem_of_getElem? h) (List.mem_of_getElem? (W.head i)))

/-- A tile at the end of a wire is the tile of its variable or the tile of its clause. -/
theorem end_cases {i : Fin (occurrences φ).length} {x : ℕ × ℕ} (hx : ¬ Inside path x)
    (h : x ∈ path i) : x = vp (occurrences φ)[i].lit.1 ∨ x = cp (occurrences φ)[i].clause := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem h
  have h' : (path i)[j]? = some x := List.getElem?_eq_some_iff.2 ⟨hj, he⟩
  by_cases h0 : j = 0
  · subst h0; exact .inl (Option.some.inj (h'.symm.trans (W.head i)))
  · by_cases h1 : j + 1 < (path i).length
    · exact (hx ⟨i, j, h', by omega, h1⟩).elim
    · obtain rfl : j = (path i).length - 1 := by omega
      exact .inr (Option.some.inj (h'.symm.trans (W.last i)))

/-- **Directions of the wires correspond to satisfying assignments.** -/
theorem directions_iff_satisfiable :
    (∃ c : Fin (occurrences φ).length → Bool,
      ∀ x, ¬ Inside path x → EndOK path cp x (Points path c x)) ↔ φ.Satisfiable := by
  classical
  constructor
  · rintro ⟨c, h⟩
    refine ⟨fun v => decide (∃ i : Fin (occurrences φ).length, (occurrences φ)[i].lit = (v, true) ∧ c i = true), ?_⟩
    rw [CNF.eval, List.all_eq_true]
    intro C hC
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
    obtain ⟨s, ⟨i, y, hs, hadj⟩, hp⟩ := (h (cp k) (W.clause_not_inside hk)).1 ⟨k, hk, rfl⟩
    have hki : k = (occurrences φ)[i].clause :=
      W.cp_mem i k hk (hadj.elim (fun h => h.mem.1) fun h => h.mem.2)
    have hci : c i = true := by
      rw [W.points_last hs (hki ▸ W.adj_clause (hki ▸ hadj))] at hp
      simpa using hp
    obtain ⟨h1, h2, h3⟩ := mem_occurrences.1 (List.getElem_mem i.2)
    rw [getElem_congr rfl hki hk]
    refine List.any_eq_true.2 ⟨(occurrences φ)[i].lit, ?_, ?_⟩
    · have := List.getElem_mem h2
      rwa [← h3] at this
    · rcases hl : (occurrences φ)[i].lit with ⟨v, b⟩
      cases b
      · -- a true positive occurrence of `v` contradicts the tile of `v`
        simp only [Literal.eval, beq_iff_eq, decide_eq_false_iff_not]
        rintro ⟨j, hj, hcj⟩
        have hv : vp v = vp (occurrences φ)[i].lit.1 := by rw [hl]
        have hv' : vp v = vp (occurrences φ)[j].lit.1 := by rw [hj]
        have := (h (vp v) (hv ▸ W.variable_not_inside i)).2 (by
          rintro ⟨d, hd, e⟩; exact W.vp_ne i d hd (hv ▸ e))
        refine this ⟨?_, ?_⟩
        · obtain ⟨y, s, h5, h6⟩ := W.first_adj j
          rw [← hv'] at h5 h6
          exact ⟨s, ⟨j, y, by rw [hj], h6, .inl h5⟩, (W.points_first h6 h5).2 hcj⟩
        · obtain ⟨y, s, h5, h6⟩ := W.first_adj i
          rw [← hv] at h5 h6
          exact ⟨s, ⟨i, y, by rw [hl], h6, .inl h5⟩, (W.points_first h6 h5).2 hci⟩
      · simp only [Literal.eval, beq_iff_eq, decide_eq_true_eq]
        exact ⟨i, hl, hci⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨fun i => (occurrences φ)[i].lit.eval τ, fun x hx => ⟨?_, ?_⟩⟩
    · rintro ⟨k, hk, rfl⟩
      rw [CNF.eval, List.all_eq_true] at hτ
      obtain ⟨l, hl, hl'⟩ := List.any_eq_true.1 (hτ _ (List.getElem_mem hk))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem
        (mem_occurrences.2 ⟨hk, hj, rfl⟩ : (⟨k, j, φ[k][j]⟩ : Occurrence ℕ) ∈ occurrences φ)
      obtain ⟨y, s, h1, h2⟩ := W.last_adj ⟨i, hi⟩
      have e1 : (occurrences φ)[(⟨i, hi⟩ : Fin _)].clause = k := by
        simp only [Fin.getElem_fin, hi']
      rw [e1] at h1 h2
      refine ⟨s, ⟨_, y, h2, .inr h1⟩, ?_⟩
      rw [W.points_last h2 h1]
      simp only [Fin.getElem_fin, hi', hl']
      simp
    · rintro hc ⟨⟨s, ⟨i, y, hi, hs, ha⟩, hp⟩, t, ⟨j, z, hj, ht, hb⟩, hq⟩
      have hxi := (W.end_cases hx (ha.elim (fun h => h.mem.1) fun h => h.mem.2)).resolve_right
        fun e => hc ⟨_, clause_lt i, e⟩
      have hxj := (W.end_cases hx (hb.elim (fun h => h.mem.1) fun h => h.mem.2)).resolve_right
        fun e => hc ⟨_, clause_lt j, e⟩
      have hv := W.vp_inj i j (hxi.symm.trans hxj)
      rw [W.points_first hs (hxi ▸ W.adj_variable (hxi ▸ ha))] at hp
      rw [W.points_first ht (hxj ▸ W.adj_variable (hxj ▸ hb))] at hq
      simp only [Literal.eval, beq_iff_eq, hi, hj, hv] at hp hq
      rw [hp] at hq
      exact absurd hq (by decide)

/-- Consistent directions of all ports that satisfy the conditions of all tiles exist if and only if
the formula is satisfiable. -/
theorem exists_directions_iff :
    (∃ S : ℕ × ℕ → Side → Prop, (∀ x s y, Next x s y → HasPort path x s → (S x s ↔ ¬ S y s.opp)) ∧
      (∀ x, Inside path x → ∃ s, HasPort path x s ∧ ¬ S x s) ∧
        ∀ x, ¬ Inside path x → EndOK path cp x (S x)) ↔ φ.Satisfiable :=
  (W.toWires.directions_iff (C := EndOK path cp) fun _ _ _ h => EndOK.mono h).trans W.directions_iff_satisfiable

end FormulaWires

end Doors.Tiles
