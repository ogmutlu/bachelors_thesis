import Doors.Motion.SatSound

/-!
# A satisfying assignment gives a path through the layout
-/

namespace Doors.Motion

open Side

/-- Completeness of a layout for paths that are given by their states and times. -/
theorem solvable_of_timed {md : Mode} {W H : ℕ} {K : Pos → Kind} {s g : Pos} (hG : Layout W H K s g)
    (ρ : Pos → Option Side → ℕ → Prop) (N : ℕ) (start : ∃ k, ρ s none k)
    (entr : ∀ T a k, ρ T a k → T ∈ positions W H ∧ a ∈ (K T).entries ∧ k ≤ N)
    (excl : ∀ T a k a' k', ρ T a k → ρ T a' k' → a = a' ∧ k = k')
    (succ : ∀ T a k, ρ T a k → T ≠ g → ∃ t ∈ (K T).exits a, ∃ T' k', Next T t T' ∧ ρ T' (some t.opp) k' ∧ k < k') :
    (gridFloor md W H K s g).Solvable (acts md) := by
  classical
  let τ : Pos × Option Side → ℕ := fun x => if h : ∃ k, ρ x.1 x.2 k then h.choose else 0
  have hτ : ∀ T a k, ρ T a k → τ (T, a) = k := by
    intro T a k h
    have h' : ∃ k, ρ T a k := ⟨k, h⟩
    have e : τ (T, a) = h'.choose := dite_eq_left h'
    rw [e]; exact (excl _ _ _ _ _ h'.choose_spec h).2
  refine solvable_of_path hG {x | ∃ k, ρ x.1 x.2 k} τ N start ?_ ?_ ?_ ?_
  · rintro ⟨T, a⟩ ⟨k, h⟩
    exact ⟨(entr _ _ _ h).1, (entr _ _ _ h).2.1⟩
  · rintro T b b' ⟨k, h⟩ ⟨k', h'⟩
    exact (excl _ _ _ _ _ h h').1
  · rintro ⟨T, a⟩ ⟨k, h⟩
    rw [hτ _ _ _ h]; exact (entr _ _ _ h).2.2
  · rintro ⟨T, a⟩ ⟨k, h⟩ hg
    obtain ⟨t, h1, T', k', h2, h3, h4⟩ := succ _ _ _ h hg
    exact ⟨t, h1, T', h2, ⟨k', h3⟩, by rw [hτ _ _ _ h, hτ _ _ _ h3]; exact h4⟩

/-- The path that chooses the side `pick` where it can. -/
def walk (K : ℕ → ℕ → Kind) (pick : Side) : ℕ → LState → List LState
  | 0, _ => []
  | n + 1, (q, a) =>
    let ex := (K q.1 q.2).exits (some a)
    let t := if pick ∈ ex then pick else ex.headD D
    (q, a) :: match localNext q t with
      | some q' => walk K pick n (q', t.opp)
      | none => []

/-- A state of a block with its phase (0 for the strand of the block, 1 for the lane, 2 for the next strand)
and its time. -/
abbrev TState := LState × ℕ × ℕ

/-- Add phases and times. -/
def timed (l : List LState) (ph r : ℕ) : List TState := l.zipIdx.map fun x => (x.1, ph, r + x.2)

/-- The states of a path in a block: `s` and `s'` say whether the clause is satisfied before this block and
before the next one, and `b` is the value of the variable. -/
def table (f l mt mf s s' b : Bool) : List TState :=
  let K := rowKind f l mt mf
  (if s then timed (walk K L 40 ((0, 5), U)) 0 0 ++ timed (walk K L 40 ((0, 2), L)) 0 20
    else timed (walk K R 40 ((0, 5), U)) 0 0) ++
  if l then [] else (if s' then timed (walk K D 40 ((8, 3), R)) 2 3 else []) ++
    if b then timed (walk K (if s then U else R) 40 ((1, 0), D)) 1 0
      else timed (walk K (if s || mf then L else U) 40 ((8, 0), D)) 1 0

/-- The flags of a block fit together. -/
def Flags (f l mt mf s s' b : Bool) : Prop :=
  (f && l) = false ∧ (f = true → s = false) ∧ (l = true → s = true) ∧
    (l = false → s = false → s' = true → (if b then mt else mf) = true)

instance (f l mt mf s s' b : Bool) : Decidable (Flags f l mt mf s s' b) := by unfold Flags; infer_instance

/-- A state of the table is left within the block. -/
def Inside (tab : List TState) (e : TState) (t : Side) : Prop :=
  ∃ e' ∈ tab, localNext e.1.1 t = some e'.1.1 ∧ e'.1.2 = t.opp ∧ e'.2.1 = e.2.1 ∧ e.2.2 < e'.2.2

instance (tab : List TState) (e : TState) (t : Side) : Decidable (Inside tab e t) := by unfold Inside; infer_instance

/-- A state of the table leaves the block. -/
def Outside (f l s b : Bool) (e : TState) (t : Side) : Prop :=
  (t = D ∧ e.1.1 = (0, 0) ∧ e.2.1 = 0) ∨ (t = U ∧ e.1.1 = (lane b, 5) ∧ e.2.1 = 1 ∧ l = false) ∨
    (t = L ∧ e.1.1 = (0, 3) ∧ e.2.1 = 0 ∧ e.2.2 < 3 ∧ s = true ∧ f = false) ∨
    (t = R ∧ e.1.1 = (8, 2) ∧ e.2.1 = 2 ∧ e.2.2 < 20 ∧ l = false)

instance (f l s b : Bool) (e : TState) (t : Side) : Decidable (Outside f l s b e t) := by unfold Outside; infer_instance

/-- The properties of a table. -/
def TableOk (f l mt mf s s' b : Bool) (tab : List TState) : Prop :=
  (tab.map fun e => e.1.1).Nodup ∧
    (∀ e ∈ tab, e.1.1.1 < 9 ∧ e.1.1.2 < 6 ∧ (l = true → e.1.1.1 = 0) ∧ e.1.2 ∈ (rowKind f l mt mf e.1.1.1 e.1.1.2).ins ∧
      e.2.1 < 3 ∧ e.2.2 < 32) ∧
    (∀ e ∈ tab, ∃ t ∈ (rowKind f l mt mf e.1.1.1 e.1.1.2).exits (some e.1.2), Inside tab e t ∨ Outside f l s b e t)

instance (f l mt mf s s' b : Bool) (tab : List TState) : Decidable (TableOk f l mt mf s s' b tab) := by
  unfold TableOk; infer_instance

/-- The states where a path enters a block. -/
def TableIn (l s s' b : Bool) (tab : List TState) : Prop :=
  (((0, 5), U), 0, 0) ∈ tab ∧ (s = true → (((0, 2), L), 0, 20) ∈ tab) ∧
    (l = false → s' = true → (((8, 3), R), 2, 3) ∈ tab) ∧ (l = false → (((lane b, 0), D), 1, 0) ∈ tab)

set_option synthInstance.maxSize 2000 in
instance (l s s' b : Bool) (tab : List TState) : Decidable (TableIn l s s' b tab) := by unfold TableIn; infer_instance

theorem table_ok : ∀ f l mt mf s s' b : Bool, Flags f l mt mf s s' b →
    TableOk f l mt mf s s' b (table f l mt mf s s' b) := by decide +kernel

theorem table_in : ∀ f l mt mf s s' b : Bool, Flags f l mt mf s s' b → TableIn l s s' b (table f l mt mf s s' b) := by
  decide +kernel

/-! ### The whole path -/

section

variable (n m : ℕ) (mark : ℕ → ℕ → Bool → Bool) (b : ℕ → Bool)

/-- One of the first `j` variables satisfies the clause `i`. -/
def before (i j : ℕ) : Bool := (List.range j).any fun j' => mark i j' (b j')

/-- The path in a block. -/
def tableAt (i j : ℕ) : List TState :=
  table (decide (j = 0)) (decide (j = n)) (mark i j true) (mark i j false) (before mark b i j) (before mark b i (j + 1)) (b j)

/-- The time in row `c` of phase `p`. -/
def time (p c r : ℕ) : ℕ := (p * (m + 2) + c) * 32 + r

/-- The row of a block, as counted in the direction of the path. -/
def rowOf (i ph : ℕ) : ℕ := if ph = 1 then i + 1 else m - i

/-- The path through the layout, with times. -/
inductive OnPath : Pos → Option Side → ℕ → Prop
  | block (i j : ℕ) (e : TState) (hi : i < m) (hj : j ≤ n) (he : e ∈ tableAt n mark b i j) :
      OnPath (at_ i j e.1.1) (some e.1.2) (time m (2 * j + e.2.1) (rowOf m i e.2.1) e.2.2)
  | botIn (j : ℕ) (hj : j ≤ n) : OnPath (9 * j + 0, 0) (some U) (time m (2 * j) (m + 1) 0)
  | bot (j u : ℕ) (hj : j < n) (h0 : 0 < u) (hu : u < 9) (h : b j = true → u = 1) :
      OnPath (9 * j + u, 0) (some L) (time m (2 * j + 1) 0 u)
  | topOut (j : ℕ) (hj : j ≤ n) :
      OnPath (9 * j + 0, 6 * m + 1) (if j = 0 then none else some L) (time m (2 * j) 0 0)
  | top (j u : ℕ) (hj : j < n) (h0 : 0 < u) (hu : u < 9) (h : b j = false → u = 8) :
      OnPath (9 * j + u, 6 * m + 1) (some (if u = lane (b j) then D else L)) (time m (2 * j + 1) (m + 1) u)

end

section

variable {n m : ℕ} {mark : ℕ → ℕ → Bool → Bool} {b : ℕ → Bool}

theorem time_lt_r {p c r r' : ℕ} (h : r < r') : time m p c r < time m p c r' := by unfold time; omega

theorem time_lt_c {p c c' r r' : ℕ} (h : c < c') (hr : r < 32) : time m p c r < time m p c' r' := by unfold time; omega

theorem time_lt_p {p c c' r r' : ℕ} (h : c < m + 2) (hr : r < 32) : time m p c r < time m (p + 1) c' r' := by
  unfold time
  have : (p + 1) * (m + 2) = p * (m + 2) + (m + 2) := by ring
  omega

theorem time_le {p c r : ℕ} (hp : p ≤ 2 * n + 2) (hc : c ≤ m + 1) (hr : r < 32) :
    time m p c r ≤ time m (2 * n + 2) (m + 1) 32 := by
  unfold time
  have : p * (m + 2) ≤ (2 * n + 2) * (m + 2) := Nat.mul_le_mul_right _ hp
  omega

theorem before_zero (i : ℕ) : before mark b i 0 = false := rfl

theorem before_succ (i j : ℕ) : before mark b i (j + 1) = (before mark b i j || mark i j (b j)) := by
  simp [before, List.range_succ]

theorem flags (hn : 0 < n) (hb : ∀ i < m, ∃ j < n, mark i j (b j) = true) {i j : ℕ} (hi : i < m) :
    Flags (decide (j = 0)) (decide (j = n)) (mark i j true) (mark i j false) (before mark b i j)
      (before mark b i (j + 1)) (b j) := by
  refine ⟨?_, fun h => ?_, fun h => ?_, fun _ h h' => ?_⟩
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · rw [of_decide_eq_true h]; exact before_zero i
  · rw [of_decide_eq_true h]
    obtain ⟨j', h1, h2⟩ := hb i hi
    exact List.any_eq_true.2 ⟨j', List.mem_range.2 h1, h2⟩
  · rw [before_succ, h, Bool.false_or] at h'
    cases hbj : b j <;> rw [hbj] at h' <;> simpa using h'

theorem at_inj {i j i' j' : ℕ} {q q' : ℕ × ℕ} (h1 : q.1 < 9) (h2 : q.2 < 6) (h1' : q'.1 < 9) (h2' : q'.2 < 6)
    (h : at_ i j q = at_ i' j' q') : i = i' ∧ j = j' ∧ q = q' := by
  obtain ⟨h3, h4⟩ := Prod.mk.inj h
  exact ⟨by omega, by omega, Prod.ext (by omega) (by omega)⟩

theorem map_nodup_inj {α β : Type*} {f : α → β} {l : List α} (h : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (e : f x = f y) : x = y := List.inj_on_of_nodup_map h hx hy e

theorem cast_path {T T' : Pos} {a a' : Option Side} {k k' : ℕ} (h : OnPath n m mark b T a k) (h1 : T = T') (h2 : a = a')
    (h3 : k = k') : OnPath n m mark b T' a' k' := h1 ▸ h2 ▸ h3 ▸ h

/-- **Completeness of the layout.** -/
theorem solvable_of_sat (md : Mode) (hn : 0 < n) (hb : ∀ i < m, ∃ j < n, mark i j (b j) = true) :
    (gridFloor md (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) (9 * n, 0)).Solvable (acts md) := by
  have ok := fun {i j : ℕ} (hi : i < m) => table_ok _ _ _ _ _ _ _ (flags (j := j) hn hb hi)
  have inn := fun {i j : ℕ} (hi : i < m) => table_in _ _ _ _ _ _ _ (flags (j := j) hn hb hi)
  have lb : ∀ v, lane v = 1 ∨ lane v = 8 := by intro v; cases v <;> simp [lane]
  refine solvable_of_timed (satLayout hn mark) (OnPath n m mark b) (time m (2 * n + 2) (m + 1) 32)
    ⟨_, OnPath.topOut 0 (Nat.zero_le _)⟩ ?_ ?_ ?_
  · intro T a k h
    cases h with
    | block i j e hi hj he =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (ok hi).2.1 e he
      have hq : j < n ∨ (j = n ∧ e.1.1.1 = 0) := by
        rcases hj.lt_or_eq with h | h
        exacts [.inl h, .inr ⟨h, h3 (decide_eq_true h)⟩]
      refine ⟨mem_positions.2 ⟨by simp only [at_]; omega, by simp only [at_]; omega⟩, ?_, time_le (by omega) ?_ h6⟩
      · rw [satKind_row hi hq h1 h2]
        have hne : rowKind (decide (j = 0)) (decide (j = n)) (mark i j true) (mark i j false) e.1.1.1 e.1.1.2 ≠ .start := by
          intro hs; rw [hs] at h4; simp [Kind.ins] at h4
        generalize rowKind (decide (j = 0)) (decide (j = n)) (mark i j true) (mark i j false) e.1.1.1 e.1.1.2 = K at h4 hne ⊢
        cases K <;> first | exact absurd rfl hne | exact List.mem_map_of_mem h4
      · unfold rowOf; split <;> omega
    | botIn j hj =>
      refine ⟨mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ?_, time_le (by omega) (by omega) (by omega)⟩
      rw [satKind_bot (by omega) (by omega)]
      by_cases h : j = n <;> simp [botKind, h, Kind.entries, Kind.ins]
    | bot j u hj h0 hu h =>
      refine ⟨mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ?_, time_le (by omega) (by omega) (by omega)⟩
      rw [satKind_bot (.inl hj) hu, decide_eq_false (by omega)]
      interval_cases u <;> decide
    | topOut j hj =>
      refine ⟨mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ?_, time_le (by omega) (by omega) (by omega)⟩
      rw [satKind_top (by omega) (by omega)]
      by_cases h : j = 0 <;> simp [topKind, h, Kind.entries, Kind.ins]
    | top j u hj h0 hu h =>
      refine ⟨mem_positions.2 ⟨by simp only; omega, by simp only; omega⟩, ?_, time_le (by omega) (by omega) (by omega)⟩
      rw [satKind_top (.inl hj) hu]
      generalize decide (j = 0) = f
      cases hbj : b j with
      | false => obtain rfl := h hbj; revert f; decide
      | true => revert f; interval_cases u <;> decide
  · have key : ∀ T a k, OnPath n m mark b T a k → ∀ T' a' k', OnPath n m mark b T' a' k' → T = T' → a = a' ∧ k = k' := by
      intro T a k h T' a' k' h' eT
      cases h with
      | block i j e hi hj he =>
        obtain ⟨h1, h2, -, -, -, -⟩ := (ok hi).2.1 e he
        cases h' with
        | block i' j' e' hi' hj' he' =>
          obtain ⟨h1', h2', -, -, -, -⟩ := (ok hi').2.1 e' he'
          obtain ⟨rfl, rfl, h3⟩ := at_inj h1 h2 h1' h2' eT
          obtain rfl := map_nodup_inj (ok hi).1 he he' h3
          exact ⟨rfl, rfl⟩
        | botIn => have := congrArg Prod.snd eT; simp only [at_] at this; omega
        | bot => have := congrArg Prod.snd eT; simp only [at_] at this; omega
        | topOut => have := congrArg Prod.snd eT; simp only [at_] at this; omega
        | top => have := congrArg Prod.snd eT; simp only [at_] at this; omega
      | botIn j hj =>
        obtain ⟨e1, e2⟩ := Prod.mk.inj eT
        cases h' with
        | block i' j' e' hi' hj' he' => simp only [at_] at e2; omega
        | botIn j' hj' => obtain rfl : j = j' := by omega
                          exact ⟨rfl, rfl⟩
        | bot j' u' => omega
        | topOut => omega
        | top => omega
      | bot j u hj h0 hu h =>
        obtain ⟨e1, e2⟩ := Prod.mk.inj eT
        cases h' with
        | block i' j' e' hi' hj' he' => simp only [at_] at e2; omega
        | botIn j' hj' => omega
        | bot j' u' => obtain rfl : j = j' := by omega
                       obtain rfl : u = u' := by omega
                       exact ⟨rfl, rfl⟩
        | topOut => omega
        | top => omega
      | topOut j hj =>
        obtain ⟨e1, e2⟩ := Prod.mk.inj eT
        cases h' with
        | block i' j' e' hi' hj' he' =>
          have := ((ok hi').2.1 e' he').2.1
          simp only [at_] at e2; omega
        | botIn j' hj' => omega
        | bot j' u' => omega
        | topOut j' hj' => obtain rfl : j = j' := by omega
                           exact ⟨rfl, rfl⟩
        | top => omega
      | top j u hj h0 hu h =>
        obtain ⟨e1, e2⟩ := Prod.mk.inj eT
        cases h' with
        | block i' j' e' hi' hj' he' =>
          have := ((ok hi').2.1 e' he').2.1
          simp only [at_] at e2; omega
        | botIn j' hj' => omega
        | bot j' u' => omega
        | topOut j' hj' => omega
        | top j' u' => obtain rfl : j = j' := by omega
                       obtain rfl : u = u' := by omega
                       exact ⟨rfl, rfl⟩
    exact fun T a k a' k' h h' => key _ _ _ h _ _ _ h' rfl
  · intro T a k h hg
    cases h with
    | block i j e hi hj he =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (ok hi).2.1 e he
      have hq : j < n ∨ (j = n ∧ e.1.1.1 = 0) := by
        rcases hj.lt_or_eq with h | h
        exacts [.inl h, .inr ⟨h, h3 (decide_eq_true h)⟩]
      obtain ⟨t, ht, hio⟩ := (ok hi).2.2 e he
      rw [satKind_row hi hq h1 h2]
      refine ⟨t, ht, ?_⟩
      rcases hio with ⟨e', he', h7, h8, h9, h10⟩ | ⟨rfl, h7, h8⟩ | ⟨rfl, h7, h8, h9⟩ | ⟨rfl, h7, h8, h9, h10, h11⟩ |
        ⟨rfl, h7, h8, h9, h10⟩
      · refine ⟨_, _, localNext_some h7, cast_path (.block i j e' hi hj he') rfl (by rw [h8]) rfl, ?_⟩
        rw [h9]; exact time_lt_r h10
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · refine ⟨_, _, ⟨?_, ?_⟩, .botIn j hj, ?_⟩
          · simp only [at_, h7]
          · simp only [at_, h7]
          · rw [h8]; exact time_lt_c (by simp [rowOf]) h6
        · refine ⟨_, _, ⟨?_, ?_⟩, .block (i - 1) j _ (by omega) hj (inn (by omega)).1, ?_⟩
          · simp only [at_, h7]
          · simp only [at_, h7]; omega
          · rw [h8]; exact time_lt_c (by simp only [rowOf]; split <;> omega) h6
      · have hjn : j < n := lt_of_le_of_ne hj (of_decide_eq_false h9)
        by_cases him : i + 1 = m
        · refine ⟨_, _, ⟨?_, ?_⟩, cast_path (.top j (lane (b j)) hjn (by rcases lb (b j) with h | h <;> omega)
            (by rcases lb (b j) with h | h <;> omega) (fun h => by rw [h]; rfl)) rfl (by rw [ite_eq_left rfl]; rfl) rfl, ?_⟩
          · simp only [at_, h7]
          · simp only [at_, h7]; omega
          · rw [h8]; exact time_lt_c (by simp only [rowOf, ite_true]; omega) h6
        · refine ⟨_, _, ⟨?_, ?_⟩, .block (i + 1) j _ (by omega) hj ((inn (by omega)).2.2.2 h9), ?_⟩
          · simp only [at_, h7]
          · simp only [at_, h7]; omega
          · rw [h8]; exact time_lt_c (by simp only [rowOf, ite_true]; omega) h6
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (of_decide_eq_false h11)
        refine ⟨_, _, ⟨?_, ?_⟩, .block i j _ hi (by omega) ((inn hi).2.2.1 (decide_eq_false (by omega)) h10), ?_⟩
        · simp only [at_, h7]; omega
        · simp only [at_, h7]
        · rw [h8, show 2 * (j + 1) + 0 = 2 * j + 2 by omega]
          exact time_lt_r h9
      · have hjn : j < n := lt_of_le_of_ne hj (of_decide_eq_false h10)
        have hs : before mark b i (j + 1) = true := by
          by_contra hs
          have h12 : ∀ f l mt mf s s' b : Bool, s' = false → ∀ e ∈ table f l mt mf s s' b, e.2.1 ≠ 2 := by decide +kernel
          exact h12 _ _ _ _ _ _ _ (by simpa using hs) e he h8
        refine ⟨_, _, ⟨?_, ?_⟩, .block i (j + 1) _ hi (by omega) ((inn hi).2.1 hs), ?_⟩
        · simp only [at_, h7]; omega
        · simp only [at_, h7]
        · rw [h8, show 2 * (j + 1) + 0 = 2 * j + 2 by omega]
          exact time_lt_r h9
    | botIn j hj =>
      have hjn : j < n := by
        rcases hj.lt_or_eq with h | rfl
        exacts [h, absurd rfl hg]
      rw [satKind_bot (.inl hjn) (by omega), decide_eq_false (by omega)]
      exact ⟨R, by decide, (9 * j + 1, 0), _, ⟨rfl, rfl⟩, .bot j 1 hjn (by omega) (by omega) (fun _ => rfl), time_lt_p (by omega) (by omega)⟩
    | bot j u hj h0 hu h =>
      rw [satKind_bot (.inl hj) hu, decide_eq_false (by omega)]
      -- upwards into the lane
      have up : u = lane (b j) → ∃ T' k', Next (9 * j + u, 0) U T' ∧ OnPath n m mark b T' (some U.opp) k' ∧
          time m (2 * j + 1) 0 u < k' := by
        rintro rfl
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact ⟨(9 * j + lane (b j), 6 * 0 + 1), _, ⟨rfl, rfl⟩, cast_path (.top j (lane (b j)) hj h0 hu (fun h => by rw [h]; rfl)) rfl
            (by rw [ite_eq_left rfl]; rfl) rfl, time_lt_c (by omega) (by omega)⟩
        · exact ⟨at_ 0 j (lane (b j), 0), _, ⟨rfl, rfl⟩, .block 0 j _ hm hj.le ((inn hm).2.2.2 (decide_eq_false (by omega))),
            time_lt_c (by simp [rowOf]) (by omega)⟩
      cases hbj : b j with
      | true =>
        obtain rfl := h hbj
        exact ⟨U, by decide, up (by rw [hbj]; rfl)⟩
      | false =>
        by_cases h8 : u = 8
        · subst h8
          exact ⟨U, by decide, up (by rw [hbj]; rfl)⟩
        · refine ⟨R, ?_, (9 * j + (u + 1), 0), _, ⟨rfl, rfl⟩, .bot j (u + 1) hj (by omega) (by omega) (by simp [hbj]),
            time_lt_r (by omega)⟩
          have : u < 8 := by omega
          interval_cases u <;> decide
    | topOut j hj =>
      rw [satKind_top (by omega) (by omega)]
      refine ⟨D, by by_cases h : j = 0 <;> simp [topKind, h, Kind.exits, Kind.outs], ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨(9 * j + 0, 0), _, ⟨rfl, rfl⟩, .botIn j hj, time_lt_c (by omega) (by omega)⟩
      · refine ⟨at_ (m - 1) j (0, 5), _, ⟨rfl, ?_⟩, .block (m - 1) j _ (by omega) hj (inn (by omega)).1, ?_⟩
        · simp only [at_]; omega
        · exact time_lt_c (by simp only [rowOf]; split <;> omega) (by omega)
    | top j u hj h0 hu h =>
      rw [satKind_top (.inl hj) hu]
      by_cases h8 : u = 8
      · subst h8
        refine ⟨R, ?_, (9 * (j + 1) + 0, 6 * m + 1), _, ⟨?_, rfl⟩, cast_path (.topOut (j + 1) hj) rfl (by simp [Side.opp]) rfl, ?_⟩
        · generalize decide (j = 0) = f
          split <;> revert f <;> decide
        · simp only; omega
        · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; exact time_lt_p (by omega) (by omega)
      · have hbj : b j = true := by
          by_contra hbj; exact h8 (h (by simpa using hbj))
        refine ⟨R, ?_, (9 * j + (u + 1), 6 * m + 1), _, ⟨rfl, rfl⟩, cast_path (.top j (u + 1) hj (by omega) (by omega)
          (by simp [hbj])) rfl (by rw [hbj, ite_eq_right (by simp only [lane, ite_true]; omega)]; rfl) rfl, time_lt_r (by omega)⟩
        rw [hbj]
        generalize decide (j = 0) = f
        have : u < 8 := by omega
        revert f
        interval_cases u <;> decide

/-- **The layout is correct.** -/
theorem solvable_iff (md : Mode) (hn : 0 < n) :
    (gridFloor md (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) (9 * n, 0)).Solvable (acts md) ↔
      ∃ b : ℕ → Bool, ∀ i < m, ∃ j < n, mark i j (b j) = true := by
  constructor
  · intro h
    obtain ⟨Vis, a, hT⟩ := track_of_solvable (satLayout hn mark) h
    exact sat_of_track hT hn
  · rintro ⟨b, hb⟩
    exact solvable_of_sat md hn hb

end

end Doors.Motion
