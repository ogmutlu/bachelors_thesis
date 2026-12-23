import Doors.Motion.GridComplete

/-!
# The layout for a formula

The agent walks through `n + 1` clause columns (one tile wide) and `n` variable columns (eight tiles
wide) in turn, downwards through the former and upwards through the latter. There is one row of blocks
for each clause.

In a variable column the agent has two lanes, the left one for *true*. In a clause column it chooses in
each row between a loop to the right (*this clause is not satisfied yet*) and a loop to the left
(*satisfied by one of the variables before*). In each row, each lane has two branches. The left branch
crosses the loop from the left, the right branch crosses the loop from the right. A loop is shorter if
the lane satisfies the clause, so that one branch is not blocked.
-/

namespace Doors.Motion

open Side

/-- The tiles of a block, by column `u < 9` and row `v < 6`. The flags say whether this is the first or
the last clause column, and whether *true* or *false* satisfies the clause. -/
def rowKind (first last mt mf : Bool) (u v : ℕ) : Kind :=
  match u, v with
  | 0, 3 => if first then .path U R else if last then .path U L else .fork U L R
  | 0, 2 => if first then .path R D else if last then .path L D else .merge L R D
  | 0, _ => .path U D
  | 1, 0 => .fork D U R | 1, 1 => .path D U | 1, 2 => .cross false | 1, 3 => .cross true
  | 1, 4 => .merge D R U | 1, _ => .path D U
  | 2, 0 => .path L R | 2, 1 => .blank | 2, 2 => if mf then .path U L else .path R L
  | 2, 3 => if mf then .path L D else .path L R | 2, 4 => .path R L | 2, _ => .blank
  | 3, 0 => .path L R | 3, 1 => .path R U | 3, 2 => if mf then .path D U else .cross false
  | 3, 3 => if mf then .path D U else .cross true | 3, 4 => .cross false | 3, _ => .path D R
  | 4, 0 => .path L R | 4, 1 => .path R L | 4, 2 => if mf then .blank else .path U L
  | 4, 3 => if mf then .blank else .path L D | 4, 4 => .path R L | 4, _ => .path L R
  | 5, 0 => .path L R | 5, 1 => .path R L | 5, 2 => if mt then .blank else .path U R
  | 5, 3 => if mt then .blank else .path R D | 5, 4 => .path R L | 5, _ => .path L R
  | 6, 0 => .path L U | 6, 1 => .cross false | 6, 2 => if mt then .path D U else .cross true
  | 6, 3 => if mt then .path D U else .cross false | 6, 4 => .path D L | 6, _ => .path L R
  | 7, 0 => .blank | 7, 1 => .path R L | 7, 2 => if mt then .path U R else .path L R
  | 7, 3 => if mt then .path R D else .path R L | 7, 4 => .blank | 7, _ => .path L R
  | 8, 0 => .path D U | 8, 1 => .fork D U L | 8, 2 => .cross true | 8, 3 => .cross false
  | 8, 4 => .path D U | 8, _ => .merge D L U
  | _, _ => .blank

/-- The bottom row. -/
def botKind (last : Bool) (u : ℕ) : Kind :=
  if u = 0 then if last then .goal else .path U R else if u = 1 then .fork L U R else if u = 8 then .path L U else .path L R

/-- The top row. -/
def topKind (first : Bool) (u : ℕ) : Kind :=
  if u = 0 then if first then .start else .path L D else if u = 1 then .path D R else if u = 8 then .merge L D R
    else .path L R

/-- The tiles for `n` variables and `m` clauses; `mark i j b` says that the value `b` of the variable
`j` satisfies the clause `i`. -/
def satKind (n m : ℕ) (mark : ℕ → ℕ → Bool → Bool) (T : Pos) : Kind :=
  if n < T.1 / 9 ∨ (T.1 / 9 = n ∧ T.1 % 9 ≠ 0) ∨ 6 * m + 1 < T.2 then .blank
  else if T.2 = 0 then botKind (decide (T.1 / 9 = n)) (T.1 % 9)
  else if T.2 = 6 * m + 1 then topKind (decide (T.1 / 9 = 0)) (T.1 % 9)
  else rowKind (decide (T.1 / 9 = 0)) (decide (T.1 / 9 = n)) (mark ((T.2 - 1) / 6) (T.1 / 9) true)
    (mark ((T.2 - 1) / 6) (T.1 / 9) false) (T.1 % 9) ((T.2 - 1) % 6)

/-- The position of a tile of a block. -/
def at_ (i j : ℕ) (q : ℕ × ℕ) : Pos := (9 * j + q.1, 6 * i + 1 + q.2)

section

variable {n m : ℕ} {mark : ℕ → ℕ → Bool → Bool}

theorem satKind_row {i j : ℕ} {q : ℕ × ℕ} (hi : i < m) (hj : j < n ∨ (j = n ∧ q.1 = 0)) (hu : q.1 < 9) (hv : q.2 < 6) :
    satKind n m mark (at_ i j q) = rowKind (decide (j = 0)) (decide (j = n)) (mark i j true) (mark i j false) q.1 q.2 := by
  have e1 : (9 * j + q.1) / 9 = j := by omega
  have e2 : (9 * j + q.1) % 9 = q.1 := by omega
  have e3 : (6 * i + 1 + q.2 - 1) / 6 = i := by omega
  have e4 : (6 * i + 1 + q.2 - 1) % 6 = q.2 := by omega
  simp only [satKind, at_, e1, e2, e3, e4]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem satKind_bot {j u : ℕ} (hj : j < n ∨ (j = n ∧ u = 0)) (hu : u < 9) :
    satKind n m mark (9 * j + u, 0) = botKind (decide (j = n)) u := by
  have e1 : (9 * j + u) / 9 = j := by omega
  have e2 : (9 * j + u) % 9 = u := by omega
  simp only [satKind, e1, e2]
  rw [ite_eq_right (by omega)]; simp

theorem satKind_top {j u : ℕ} (hj : j < n ∨ (j = n ∧ u = 0)) (hu : u < 9) :
    satKind n m mark (9 * j + u, 6 * m + 1) = topKind (decide (j = 0)) u := by
  have e1 : (9 * j + u) / 9 = j := by omega
  have e2 : (9 * j + u) % 9 = u := by omega
  simp only [satKind, e1, e2]
  rw [ite_eq_right (by omega)]; simp

/-- Every tile of the grid is in a block, or in the bottom or top row. -/
theorem position_cases {T : Pos} (h : T ∈ positions (9 * n + 1) (6 * m + 2)) :
    (∃ i j q, T = at_ i j q ∧ i < m ∧ (j < n ∨ (j = n ∧ q.1 = 0)) ∧ q.1 < 9 ∧ q.2 < 6) ∨
      (∃ j u, T = (9 * j + u, 0) ∧ (j < n ∨ (j = n ∧ u = 0)) ∧ u < 9) ∨
      ∃ j u, T = (9 * j + u, 6 * m + 1) ∧ (j < n ∨ (j = n ∧ u = 0)) ∧ u < 9 := by
  obtain ⟨x, y⟩ := T
  have h := mem_positions.1 h
  simp only at h
  have h1 : x / 9 < n ∨ (x / 9 = n ∧ x % 9 = 0) := by omega
  have h2 : x % 9 < 9 := by omega
  by_cases hy : y = 0
  · exact .inr (.inl ⟨x / 9, x % 9, Prod.ext (by simp only; omega) hy, h1, h2⟩)
  · by_cases hy' : y = 6 * m + 1
    · exact .inr (.inr ⟨x / 9, x % 9, Prod.ext (by simp only; omega) hy', h1, h2⟩)
    · refine .inl ⟨(y - 1) / 6, x / 9, (x % 9, (y - 1) % 6), Prod.ext ?_ ?_, by omega, h1, h2, ?_⟩ <;>
        simp only [at_] <;> omega

/-! ### The tiles fit together -/

/-- The neighbour inside a block. -/
def localNext (q : ℕ × ℕ) : Side → Option (ℕ × ℕ)
  | D => if q.2 = 0 then none else some (q.1, q.2 - 1)
  | U => if q.2 < 5 then some (q.1, q.2 + 1) else none
  | L => if q.1 = 0 then none else some (q.1 - 1, q.2)
  | R => if q.1 < 8 then some (q.1 + 1, q.2) else none

theorem localNext_some {i j : ℕ} {q q' : ℕ × ℕ} {t : Side} (h : localNext q t = some q') :
    Next (at_ i j q) t (at_ i j q') := by
  obtain ⟨u, v⟩ := q
  cases t <;> simp only [localNext] at h <;> split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> refine ⟨?_, ?_⟩ <;> first | rfl | (simp only [at_]; omega)

/-- The ways out of a block. -/
def leaves (first last : Bool) (q : ℕ × ℕ) : Side → Bool
  | D => decide (q = (0, 0)) | U => decide (q = (1, 5) ∨ q = (8, 5)) && !last
  | L => decide (q = (0, 3)) && !first | R => decide (q = (8, 2)) && !last

theorem row_used : ∀ f l mt mf : Bool, ∀ u < 9, ∀ v < 6, rowKind f l mt mf u v ∈ usedKinds := by decide +kernel

theorem bot_used : ∀ l : Bool, ∀ u < 9, botKind l u ∈ usedKinds ∧ topKind l u ∈ usedKinds := by decide +kernel

set_option synthInstance.maxSize 2000 in
theorem row_outs : ∀ f l mt mf : Bool, (f && l) = false → ∀ u < 9, ∀ v < 6, (l = true → u = 0) →
    ∀ t ∈ (rowKind f l mt mf u v).outs, (∃ q ∈ localNext (u, v) t, q.1 < 9 ∧ q.2 < 6 ∧ (l = true → q.1 = 0) ∧
      t.opp ∈ (rowKind f l mt mf q.1 q.2).ins) ∨ (localNext (u, v) t = none ∧ leaves f l (u, v) t = true) := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 20000 in
theorem row_ins : ∀ f l mt mf : Bool, (f && l) = false → ∀ u < 9, ∀ v < 6, (l = true → u = 0) →
    ∀ t ∈ (rowKind f l mt mf u v).ins, (∃ q ∈ localNext (u, v) t, q.1 < 9 ∧ q.2 < 6 ∧ (l = true → q.1 = 0)) ∨
      (t = D ∧ v = 0) ∨ (t = U ∧ v = 5) ∨ (t = L ∧ u = 0 ∧ f = false) ∨ (t = R ∧ u = 8 ∧ l = false) := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
theorem row_doors : ∀ f l mt mf : Bool, U ∈ (rowKind f l mt mf 0 5).ins ∧ D ∈ (rowKind f l mt mf 1 0).ins ∧
    D ∈ (rowKind f l mt mf 8 0).ins ∧ R ∈ (rowKind f l mt mf 8 3).ins ∧ (f = false → L ∈ (rowKind f l mt mf 0 2).ins) ∧
      U ∈ (botKind l 0).ins ∧ D ∈ (topKind f 1).ins ∧ D ∈ (topKind f 8).ins ∧ (f = false → L ∈ (topKind f 0).ins) := by
  decide +kernel

set_option synthInstance.maxSize 2000 in
theorem bot_outs : ∀ l : Bool, ∀ u < 9, (l = true → u = 0) → ∀ t ∈ (botKind l u).outs,
    (t = R ∧ u < 8 ∧ l = false ∧ L ∈ (botKind l (u + 1)).ins) ∨ (t = U ∧ (u = 1 ∨ u = 8) ∧ l = false) := by decide +kernel

set_option synthInstance.maxSize 2000 in
theorem bot_ins : ∀ l : Bool, ∀ u < 9, ∀ t ∈ (botKind l u).ins, (t = U ∧ u = 0) ∨ (t = L ∧ 0 < u) := by decide +kernel

set_option synthInstance.maxSize 2000 in
theorem top_outs : ∀ f : Bool, ∀ u < 9, ∀ t ∈ (topKind f u).outs,
    (t = R ∧ 0 < u ∧ u < 8 ∧ L ∈ (topKind f (u + 1)).ins) ∨ (t = R ∧ u = 8) ∨ (t = D ∧ u = 0) := by decide +kernel

set_option synthInstance.maxSize 2000 in
theorem top_ins : ∀ f : Bool, ∀ u < 9, ∀ t ∈ (topKind f u).ins, (t = L ∧ (0 < u ∨ f = false)) ∨ (t = D ∧ 0 < u) := by
  decide +kernel

end

/-- **The tiles form a layout.** -/
theorem satLayout {n m : ℕ} (hn : 0 < n) (mark : ℕ → ℕ → Bool → Bool) :
    Layout (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) (9 * n, 0) := by
  have fl : ∀ j, (decide (j = 0) && decide (j = n)) = false := by
    intro j; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  constructor
  · intro T
    by_cases h : T ∈ positions (9 * n + 1) (6 * m + 2)
    · rcases position_cases h with ⟨i, j, q, rfl, hi, hj, hu, hv⟩ | ⟨j, u, rfl, hj, hu⟩ | ⟨j, u, rfl, hj, hu⟩
      · rw [satKind_row hi hj hu hv]; exact row_used _ _ _ _ _ hu _ hv
      · rw [satKind_bot hj hu]; exact (bot_used _ _ hu).1
      · rw [satKind_top hj hu]; exact (bot_used _ _ hu).2
    · have h : ¬ (T.1 < 9 * n + 1 ∧ T.2 < 6 * m + 2) := fun h' => h (mem_positions.2 h')
      rw [satKind, ite_eq_left (by omega)]; decide
  · have := satKind_top (n := n) (m := m) (mark := mark) (j := 0) (u := 0) (.inl hn) (by omega)
    simpa [topKind] using this
  · exact mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩
  · have := satKind_bot (n := n) (m := m) (mark := mark) (j := n) (u := 0) (.inr ⟨rfl, rfl⟩) (by omega)
    simpa [botKind] using this
  · exact mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩
  · intro T hT t ht
    rcases position_cases hT with ⟨i, j, ⟨u, v⟩, rfl, hi, hj, hu, hv⟩ | ⟨j, u, rfl, hj, hu⟩ | ⟨j, u, rfl, hj, hu⟩
    · simp only at hj hu hv
      rw [satKind_row hi hj hu hv] at ht
      rcases row_outs _ _ _ _ (fl j) u hu v hv (fun h => by have := of_decide_eq_true h; omega) t ht with
        ⟨q, h1, h2, h3, h4, h5⟩ | ⟨-, h1⟩
      · have hq : j < n ∨ (j = n ∧ q.1 = 0) := by
          rcases hj with hj | hj
          · exact .inl hj
          · exact .inr ⟨hj.1, h4 (by simp [hj.1])⟩
        refine ⟨at_ i j q, mem_positions.2 ⟨by simp only [at_]; omega, by simp only [at_]; omega⟩, localNext_some h1, ?_⟩
        rw [satKind_row hi hq h2 h3]; exact h5
      · cases t <;> simp only [leaves, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
          Prod.mk.injEq] at h1
        · obtain ⟨rfl, rfl⟩ := h1
          rcases i with _ | i
          · refine ⟨(9 * j + 0, 0), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩, ?_⟩
            rw [satKind_bot (by omega) (by omega)]
            exact (row_doors false _ false false).2.2.2.2.2.1
          · refine ⟨at_ i j (0, 5), mem_positions.2 ⟨by simp only [at_]; omega, by simp only [at_]; omega⟩,
              ⟨rfl, by simp only [at_]; omega⟩, ?_⟩
            rw [satKind_row (by omega) (by simp only [and_true]; omega) (by simp only; omega) (by simp only; omega)]
            exact (row_doors _ _ _ _).1
        · obtain ⟨h1, h2⟩ := h1
          have hjn : j < n := by omega
          have hv5 : v = 5 := by omega
          subst hv5
          by_cases him : i + 1 = m
          · subst him
            refine ⟨(9 * j + u, 6 * (i + 1) + 1), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩,
              ⟨rfl, by simp only [at_]; omega⟩, ?_⟩
            rw [satKind_top (.inl hjn) hu]
            rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact (row_doors _ false false false).2.2.2.2.2.2.1
            · exact (row_doors _ false false false).2.2.2.2.2.2.2.1
          · refine ⟨at_ (i + 1) j (u, 0), mem_positions.2 ⟨by simp only [at_]; omega, by simp only [at_]; omega⟩,
              ⟨rfl, by simp only [at_]; omega⟩, ?_⟩
            rw [satKind_row (by omega) (.inl hjn) hu (by simp only; omega)]
            rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact (row_doors _ _ _ _).2.1
            · exact (row_doors _ _ _ _).2.2.1
        · obtain ⟨⟨rfl, rfl⟩, h2⟩ := h1
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
          refine ⟨at_ i j (8, 3), mem_positions.2 ⟨by simp only [at_]; omega, by simp only [at_]; omega⟩,
            ⟨by simp only [at_]; omega, rfl⟩, ?_⟩
          rw [satKind_row hi (by simp only; omega) (by simp only; omega) (by simp only; omega)]
          exact (row_doors _ _ _ _).2.2.2.1
        · obtain ⟨⟨rfl, rfl⟩, h2⟩ := h1
          refine ⟨at_ i (j + 1) (0, 2), mem_positions.2 ⟨by simp only [at_]; omega, by simp only [at_]; omega⟩,
            ⟨by simp only [at_]; omega, rfl⟩, ?_⟩
          rw [satKind_row hi (by simp only [and_true]; omega) (by simp only; omega) (by simp only; omega)]
          exact (row_doors _ _ _ _).2.2.2.2.1 (by simp)
    · rw [satKind_bot hj hu] at ht
      rcases bot_outs _ u hu (fun h => by have := of_decide_eq_true h; omega) t ht with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2⟩
      · simp only [decide_eq_false_iff_not] at h2
        refine ⟨(9 * j + (u + 1), 0), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩, ?_⟩
        rw [satKind_bot (by omega) (by omega)]; exact h3
      · simp only [decide_eq_false_iff_not] at h2
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · refine ⟨(9 * j + u, 6 * 0 + 1), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩, ?_⟩
          rw [satKind_top hj hu]
          rcases h1 with rfl | rfl
          · exact (row_doors _ false false false).2.2.2.2.2.2.1
          · exact (row_doors _ false false false).2.2.2.2.2.2.2.1
        · refine ⟨at_ 0 j (u, 0), mem_positions.2 ⟨by simp only [at_]; omega, by simp only [at_]; omega⟩, ⟨rfl, rfl⟩, ?_⟩
          rw [satKind_row hm hj hu (by simp only; omega)]
          rcases h1 with rfl | rfl
          · exact (row_doors _ _ _ _).2.1
          · exact (row_doors _ _ _ _).2.2.1
    · rw [satKind_top hj hu] at ht
      rcases top_outs _ u hu t ht with ⟨rfl, h0, h1, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨(9 * j + (u + 1), 6 * m + 1), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩, ?_⟩
        rw [satKind_top (by omega) (by omega)]; exact h3
      · refine ⟨(9 * (j + 1) + 0, 6 * m + 1), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩,
          ⟨by simp only; omega, rfl⟩, ?_⟩
        rw [satKind_top (by omega) (by omega)]
        exact (row_doors _ false false false).2.2.2.2.2.2.2.2 (by simp)
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · refine ⟨(9 * j + 0, 0), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩, ?_⟩
          rw [satKind_bot (by omega) (by omega)]
          exact (row_doors false _ false false).2.2.2.2.2.1
        · refine ⟨at_ (m - 1) j (0, 5), mem_positions.2 ⟨by simp only [at_]; omega, by simp only [at_]; omega⟩,
            ⟨rfl, by simp only [at_]; omega⟩, ?_⟩
          rw [satKind_row (by omega) (by simp only [and_true]; omega) (by simp only; omega) (by simp only; omega)]
          exact (row_doors _ _ _ _).1
  · intro T hT t ht
    rcases position_cases hT with ⟨i, j, ⟨u, v⟩, rfl, hi, hj, hu, hv⟩ | ⟨j, u, rfl, hj, hu⟩ | ⟨j, u, rfl, hj, hu⟩
    · simp only at hj hu hv
      rw [satKind_row hi hj hu hv] at ht
      rcases row_ins _ _ _ _ (fl j) u hu v hv (fun h => by have := of_decide_eq_true h; omega) t ht with
        ⟨q, h1, h2, h3, h4⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩
      · have hq : j < n ∨ (j = n ∧ q.1 = 0) := by
          rcases hj with hj | hj
          · exact .inl hj
          · exact .inr ⟨hj.1, h4 (by simp [hj.1])⟩
        exact ⟨at_ i j q, mem_positions.2 ⟨by simp only [at_]; omega, by simp only [at_]; omega⟩, localNext_some h1⟩
      · exact ⟨(9 * j + u, 6 * i), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩⟩
      · exact ⟨(9 * j + u, 6 * i + 7), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩⟩
      · simp only [decide_eq_false_iff_not] at h1
        exact ⟨(9 * j - 1, 6 * i + 1 + v), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩,
          ⟨by simp only [at_]; omega, rfl⟩⟩
      · simp only [decide_eq_false_iff_not] at h1
        exact ⟨(9 * j + 9, 6 * i + 1 + v), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩⟩
    · rw [satKind_bot hj hu] at ht
      rcases bot_ins _ u hu t ht with ⟨rfl, rfl⟩ | ⟨rfl, h1⟩
      · exact ⟨(9 * j + 0, 1), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩⟩
      · exact ⟨(9 * j + u - 1, 0), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨by simp only; omega, rfl⟩⟩
    · rw [satKind_top hj hu] at ht
      rcases top_ins _ u hu t ht with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · simp only [decide_eq_false_iff_not] at h1
        exact ⟨(9 * j + u - 1, 6 * m + 1), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩,
          ⟨by simp only; omega, rfl⟩⟩
      · exact ⟨(9 * j + u, 6 * m), mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ⟨rfl, rfl⟩⟩

end Doors.Motion
