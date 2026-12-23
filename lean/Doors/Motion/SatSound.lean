import Doors.Motion.SatLayout

/-!
# A path through the layout satisfies the formula
-/

namespace Doors.Motion

open Side

/-- A tile of a block with an entrance. -/
abbrev LState := (ℕ × ℕ) × Side

/-- All paths through a block that begin in the given state, followed until they leave the block, are
good. -/
def follow (K : ℕ → ℕ → Kind) (good : List LState → ℕ × ℕ → Side → Bool) : ℕ → List LState → LState → Bool
  | 0, _, _ => false
  | n + 1, seen, (q, a) => ((K q.1 q.2).exits (some a)).all fun t => match localNext q t with
    | some q' => follow K good n ((q, a) :: seen) (q', t.opp)
    | none => good ((q, a) :: seen) q t

/-- Two of the states are at the same tile with different entrances. -/
def clash (l : List LState) : Bool := l.any fun x => l.any fun y => decide (x.1 = y.1 ∧ x.2 ≠ y.2)

/-- The paths of the strand of a clause column. -/
def strandGood (f l : Bool) (seen : List LState) (q : ℕ × ℕ) (t : Side) : Bool :=
  (decide (q = (0, 0) ∧ t = D ∧ ((1, 3), L) ∈ seen) && !l) || (decide (q = (0, 3) ∧ t = L) && !f)

theorem strand_follow : ∀ f l mt mf : Bool, (f && l) = false →
    follow (rowKind f l mt mf) (strandGood f l) 40 [] ((0, 5), U) = true := by decide +kernel

theorem strand_back : ∀ f l mt mf : Bool, (f && l) = false →
    follow (rowKind f l mt mf) (fun _ q t => decide (q = (0, 0) ∧ t = D)) 40 [] ((0, 2), L) = true ∨ f = true := by
  decide +kernel

theorem finger_follow : ∀ f l mt mf : Bool, l = false →
    follow (rowKind f l mt mf) (fun _ q t => decide (q = (8, 2) ∧ t = R)) 40 [] ((8, 3), R) = true := by
  decide +kernel

/-- The column of the lane for a value. -/
def lane (b : Bool) : ℕ := if b then 1 else 8

theorem lane_follow : ∀ f l mt mf b : Bool, l = false →
    follow (rowKind f l mt mf) (fun _ q t => decide (q = (lane b, 5) ∧ t = U)) 40 [] ((lane b, 0), D) = true := by
  decide +kernel

/-- If both loops are used, then the lane is blocked, unless it satisfies the clause. -/
theorem lane_blocked : ∀ f l mt mf b : Bool, l = false → (if b then mt else mf) = false →
    follow (rowKind f l mt mf) (fun s1 _ _ => follow (rowKind f l mt mf) (fun s2 _ _ =>
      follow (rowKind f l mt mf) (fun s3 _ _ => clash s3) 40 s2 ((lane b, 0), D)) 40 s1 ((8, 3), R)) 40 []
        ((1, 3), L) = true := by decide +kernel

section

variable {n m : ℕ} {mark : ℕ → ℕ → Bool → Bool} {Vis : Set (Pos × Option Side)} {a₀ : Option Side}

/-- The path visits the state of a block. -/
def VisAt (Vis : Set (Pos × Option Side)) (i j : ℕ) (y : LState) : Prop := (at_ i j y.1, some y.2) ∈ Vis

theorem Track.next (hT : Track (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) Vis (9 * n, 0) a₀)
    {T : Pos} {a : Option Side} (h : (T, a) ∈ Vis) (hne : T.2 ≠ 0 ∨ T.1 ≠ 9 * n) :
    ∃ t ∈ (satKind n m mark T).exits a, ∃ T', Next T t T' ∧ (T', some t.opp) ∈ Vis := by
  refine hT.succ _ h fun e => ?_
  obtain ⟨rfl, -⟩ := Prod.mk.inj e
  simp at hne

theorem follow_sound (hT : Track (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) Vis (9 * n, 0) a₀)
    (hn : 0 < n) {i j : ℕ} (hi : i < m) (hj : j ≤ n) {good : List LState → ℕ × ℕ → Side → Bool} : ∀ (fuel : ℕ)
      (seen : List LState) (x : LState), follow (rowKind (decide (j = 0)) (decide (j = n)) (mark i j true) (mark i j false))
        good fuel seen x = true → x.1.1 < 9 → x.1.2 < 6 → (j = n → x.1.1 = 0) → VisAt Vis i j x →
      (∀ y ∈ seen, VisAt Vis i j y) → ∃ seen' q t, good seen' q t = true ∧ (∀ y ∈ seen', VisAt Vis i j y) ∧
        ∃ T', Next (at_ i j q) t T' ∧ (T', some t.opp) ∈ Vis := by
  intro fuel
  induction fuel with
  | zero => intro seen x h; exact absurd h (by simp [follow])
  | succ k ih =>
    rintro seen ⟨⟨u, v⟩, a⟩ h h1 h2 h3 hx hs
    simp only at h1 h2 h3
    simp only [follow, List.all_eq_true] at h
    have fl : (decide (j = 0) && decide (j = n)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hK := satKind_row (n := n) (m := m) (mark := mark) (i := i) (j := j) (q := (u, v)) hi
      (by simp only; omega) h1 h2
    obtain ⟨t, ht, T', hN, hV⟩ := hT.next hx (.inl (by simp only [at_]; omega))
    rw [hK] at ht
    have hs' : ∀ y ∈ ((u, v), a) :: seen, VisAt Vis i j y := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      exacts [hx, hs y hy]
    have h4 := h t ht
    rcases row_outs _ _ _ _ fl u h1 v h2 (fun e => h3 (of_decide_eq_true e)) t
      (exits_outs (row_used _ _ _ _ u h1 v h2) ht) with ⟨q, e, h5, h6, h7, -⟩ | ⟨e, -⟩
    · have e' : localNext (u, v) t = some q := e
      rw [e'] at h4
      obtain rfl := (localNext_some (i := i) (j := j) e').unique hN
      exact ih _ (q, t.opp) h4 h5 h6 (fun e => h7 (decide_eq_true e)) hV hs'
    · rw [e] at h4
      exact ⟨_, _, _, h4, hs', T', hN, hV⟩

theorem not_clash (hT : Track (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) Vis (9 * n, 0) a₀)
    {i j : ℕ} {l : List LState} (hl : ∀ y ∈ l, VisAt Vis i j y) : clash l = false := by
  by_contra h
  simp only [Bool.not_eq_false, clash, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, y, hy, h1, h2⟩ := h
  have h3 := hl x hx
  rw [VisAt, h1] at h3
  exact h2 (Option.some.inj (hT.excl _ _ _ h3 (hl y hy)))

/-- The strand of a clause column passes a row, with one of the two loops. -/
theorem strand_step (hT : Track (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) Vis (9 * n, 0) a₀)
    (hn : 0 < n) {i j : ℕ} (hi : i < m) (hj : j ≤ n) (h : VisAt Vis i j ((0, 5), U)) :
    ((9 * j, 6 * i), some U) ∈ Vis ∧ ((j < n ∧ VisAt Vis i j ((1, 3), L)) ∨
      ∃ j', j = j' + 1 ∧ VisAt Vis i j' ((8, 3), R)) := by
  have fl : (decide (j = 0) && decide (j = n)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have down : ∀ T', Next (at_ i j (0, 0)) D T' → T' = (9 * j, 6 * i) := by
    intro T' hN; exact hN.unique ⟨rfl, rfl⟩
  obtain ⟨seen, q, t, h1, h2, T', hN, hV⟩ := follow_sound hT hn hi hj 40 [] _ (strand_follow _ _ _ _ fl) (by simp only; omega)
    (by simp only; omega) (fun _ => rfl) h (by simp)
  simp only [strandGood, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h1
  rcases h1 with ⟨⟨rfl, rfl, h1⟩, h3⟩ | ⟨⟨rfl, rfl⟩, h3⟩
  · obtain rfl := down _ hN
    exact ⟨hV, .inl ⟨by omega, h2 _ h1⟩⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3
    have e : T' = at_ i j (8, 3) := hN.unique ⟨by simp only [at_]; omega, rfl⟩
    subst e
    have hF := finger_follow (decide (j = 0)) (decide (j = n)) (mark i j true) (mark i j false)
      (decide_eq_false (by omega))
    obtain ⟨-, q, t, h4, -, T', hN, hV'⟩ := follow_sound hT hn hi (by omega) 40 [] ((8, 3), R) hF (by decide)
      (by decide) (fun _ => by omega) hV (by simp)
    simp only [decide_eq_true_eq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    have e : T' = at_ i (j + 1) (0, 2) := hN.unique ⟨by simp only [at_]; omega, rfl⟩
    subst e
    rcases strand_back _ _ (mark i (j + 1) true) (mark i (j + 1) false) fl with hB | hB
    · obtain ⟨-, q, t, h4, -, T', hN, hV'⟩ := follow_sound hT hn hi hj 40 [] _ hB (by simp only; omega)
        (by simp only; omega) (fun _ => rfl) hV' (by simp)
      simp only [decide_eq_true_eq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      obtain rfl := down _ hN
      exact ⟨hV', .inr ⟨j, rfl, hV⟩⟩
    · simp at hB

theorem strand_all (hT : Track (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) Vis (9 * n, 0) a₀)
    (hn : 0 < n) {j : ℕ} (hj : j ≤ n) (h : ∃ a, ((9 * j, 6 * m + 1), a) ∈ Vis) :
    ((9 * j, 0), some U) ∈ Vis ∧ ∀ i < m, VisAt Vis i j ((0, 5), U) := by
  have key : ∀ k ≤ m, ((9 * j, 6 * (m - k)), some U) ∈ Vis := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨a, ha⟩ := h
      obtain ⟨t, ht, T', hN, hV⟩ := hT.next ha (.inl (by simp only; omega))
      have e := satKind_top (n := n) (m := m) (mark := mark) (j := j) (u := 0) (by omega) (by omega)
      rw [Nat.add_zero] at e
      rw [e] at ht
      have : t = D := by
        by_cases h0 : j = 0 <;> simpa [topKind, h0, Kind.exits, Kind.outs] using ht
      subst this
      obtain rfl : T' = (9 * j, 6 * m) := hN.unique ⟨rfl, rfl⟩
      exact hV
    | succ k ih =>
      intro hk
      have h1 : VisAt Vis (m - (k + 1)) j ((0, 5), U) := by
        have := ih (by omega)
        have e : at_ (m - (k + 1)) j (0, 5) = (9 * j, 6 * (m - k)) := Prod.ext rfl (by simp only [at_]; omega)
        simpa only [VisAt, e] using this
      exact (strand_step hT hn (by omega) hj h1).1
  refine ⟨by simpa using key m le_rfl, fun i hi => ?_⟩
  have := key (m - (i + 1)) (by omega)
  have e : at_ i j (0, 5) = (9 * j, 6 * (m - (m - (i + 1)))) := Prod.ext rfl (by simp only [at_]; omega)
  simpa only [VisAt, e] using this

theorem along : ∀ u, 1 < u → u < 8 → ∀ b, ((botKind b u).exits (some L) = [R]) ∧ (topKind b u).exits (some L) = [R] := by
  intro u h1 h2
  interval_cases u <;> decide

/-- The agent chooses a lane, and passes all rows. -/
theorem lane_all (hT : Track (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) Vis (9 * n, 0) a₀)
    (hn : 0 < n) {j : ℕ} (hj : j < n) (h : ((9 * j, 0), some U) ∈ Vis) :
    ∃ b, (∀ i < m, VisAt Vis i j ((lane b, 0), D)) ∧ ((9 * (j + 1), 6 * m + 1), some L) ∈ Vis := by
  have hjn : decide (j = n) = false := by simp only [decide_eq_false_iff_not]; omega
  have bot : ∀ u < 9, satKind n m mark (9 * j + u, 0) = botKind false u := by
    intro u hu; rw [satKind_bot (.inl hj) hu, hjn]
  -- the choice in the bottom row
  have h1 : ((9 * j + 1, 0), some L) ∈ Vis := by
    obtain ⟨t, ht, T', hN, hV⟩ := hT.next h (.inr (by simp only; omega))
    have e := bot 0 (by omega)
    rw [Nat.add_zero] at e
    rw [e] at ht
    obtain rfl : t = R := by simpa [botKind, Kind.exits, Kind.outs] using ht
    obtain rfl : T' = (9 * j + 1, 0) := hN.unique ⟨rfl, rfl⟩
    exact hV
  have h2 : ∃ b, ((9 * j + lane b, 1), some D) ∈ Vis := by
    obtain ⟨t, ht, T', hN, hV⟩ := hT.next h1 (.inr (by simp only; omega))
    rw [bot 1 (by omega)] at ht
    have : t = U ∨ t = R := by simpa [botKind, Kind.exits, Kind.outs] using ht
    rcases this with rfl | rfl
    · obtain rfl : T' = (9 * j + 1, 1) := hN.unique ⟨rfl, rfl⟩
      exact ⟨true, hV⟩
    · obtain rfl : T' = (9 * j + 2, 0) := hN.unique ⟨rfl, rfl⟩
      have h3 : ∀ k ≤ 6, ((9 * j + (2 + k), 0), some L) ∈ Vis := by
        intro k
        induction k with
        | zero => intro _; exact hV
        | succ k ih =>
          intro hk
          obtain ⟨t, ht, T', hN, hV⟩ := hT.next (ih (by omega)) (.inr (by simp only; omega))
          rw [bot _ (by omega), (along _ (by omega) (by omega) _).1] at ht
          obtain rfl := List.mem_singleton.1 ht
          obtain rfl : T' = (9 * j + (2 + (k + 1)), 0) := hN.unique ⟨by simp only; omega, rfl⟩
          exact hV
      obtain ⟨t, ht, T', hN, hV⟩ := hT.next (h3 6 le_rfl) (.inr (by simp only; omega))
      rw [bot _ (by omega)] at ht
      obtain rfl : t = U := by simpa [botKind, Kind.exits, Kind.outs] using ht
      obtain rfl : T' = (9 * j + 8, 1) := hN.unique ⟨rfl, rfl⟩
      exact ⟨false, hV⟩
  obtain ⟨b, h2⟩ := h2
  have lb : lane b = 1 ∨ lane b = 8 := by cases b <;> simp [lane]
  have h3 : ∀ i ≤ m, ((9 * j + lane b, 6 * i + 1), some D) ∈ Vis := by
    intro i
    induction i with
    | zero => intro _; exact h2
    | succ i ih =>
      intro hi
      have hF := lane_follow (decide (j = 0)) (decide (j = n)) (mark i j true) (mark i j false) b hjn
      obtain ⟨-, q, t, h4, -, T', hN, hV'⟩ := follow_sound hT hn (i := i) (by omega) hj.le 40 [] ((lane b, 0), D) hF
        (by simp only; omega) (by simp only; omega) (fun _ => by omega) (ih (by omega)) (by simp)
      simp only [decide_eq_true_eq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      obtain rfl : T' = (9 * j + lane b, 6 * (i + 1) + 1) := hN.unique ⟨rfl, by simp only [at_]; omega⟩
      exact hV'
  refine ⟨b, fun i hi => h3 i hi.le, ?_⟩
  -- the top row
  have top : ∀ u < 9, satKind n m mark (9 * j + u, 6 * m + 1) = topKind (decide (j = 0)) u := by
    intro u hu; rw [satKind_top (.inl hj) hu]
  have h4 : ∃ a, ((9 * j + 8, 6 * m + 1), a) ∈ Vis := by
    cases b with
    | false => exact ⟨_, h3 m le_rfl⟩
    | true =>
      have h5 : ∀ k ≤ 6, ((9 * j + (2 + k), 6 * m + 1), some L) ∈ Vis := by
        intro k
        induction k with
        | zero =>
          intro _
          obtain ⟨t, ht, T', hN, hV⟩ := hT.next (h3 m le_rfl) (.inl (by simp only; omega))
          rw [show lane true = 1 from rfl, top _ (by omega)] at ht
          obtain rfl : t = R := by simpa [topKind, Kind.exits, Kind.outs] using ht
          obtain rfl : T' = (9 * j + (2 + 0), 6 * m + 1) := hN.unique ⟨rfl, rfl⟩
          exact hV
        | succ k ih =>
          intro hk
          obtain ⟨t, ht, T', hN, hV⟩ := hT.next (ih (by omega)) (.inl (by simp only; omega))
          rw [top _ (by omega), (along _ (by omega) (by omega) _).2] at ht
          obtain rfl := List.mem_singleton.1 ht
          obtain rfl : T' = (9 * j + (2 + (k + 1)), 6 * m + 1) := hN.unique ⟨by simp only; omega, rfl⟩
          exact hV
      exact ⟨_, h5 6 le_rfl⟩
  obtain ⟨a, h4⟩ := h4
  obtain ⟨t, ht, T', hN, hV⟩ := hT.next h4 (.inl (by simp only; omega))
  rw [top _ (by omega)] at ht
  obtain rfl : t = R := by simpa [topKind, Kind.exits, Kind.outs] using ht
  obtain rfl : T' = (9 * (j + 1), 6 * m + 1) := hN.unique ⟨by simp only; omega, rfl⟩
  exact hV

/-- **Soundness of the layout.** -/
theorem sat_of_track (hT : Track (9 * n + 1) (6 * m + 2) (satKind n m mark) (0, 6 * m + 1) Vis (9 * n, 0) a₀)
    (hn : 0 < n) : ∃ b : ℕ → Bool, ∀ i < m, ∃ j < n, mark i j (b j) = true := by
  have h1 : ∀ j ≤ n, ∃ a, ((9 * j, 6 * m + 1), a) ∈ Vis := by
    intro j
    induction j with
    | zero => intro _; exact ⟨none, hT.start⟩
    | succ j ih =>
      intro hj
      obtain ⟨b, -, h⟩ := lane_all hT hn (j := j) (by omega) (strand_all hT hn (by omega) (ih (by omega))).1
      exact ⟨_, h⟩
  have h2 : ∀ j, ∃ b, j < n → ∀ i < m, VisAt Vis i j ((lane b, 0), D) := by
    intro j
    by_cases hj : j < n
    · obtain ⟨b, h, -⟩ := lane_all hT hn hj (strand_all hT hn hj.le (h1 j hj.le)).1
      exact ⟨b, fun _ => h⟩
    · exact ⟨true, fun h => absurd h hj⟩
  choose b hb using h2
  refine ⟨b, fun i hi => ?_⟩
  by_contra hc
  push Not at hc
  have h3 : ∀ j ≤ n, j < n ∧ VisAt Vis i j ((1, 3), L) := by
    intro j
    induction j with
    | zero =>
      intro hj
      rcases (strand_step hT hn hi hj ((strand_all hT hn hj (h1 0 hj)).2 i hi)).2 with h | ⟨j', h, -⟩
      exacts [h, absurd h (by omega)]
    | succ j ih =>
      intro hj
      rcases (strand_step hT hn hi hj ((strand_all hT hn hj (h1 _ hj)).2 i hi)).2 with h | ⟨j', h, h'⟩
      · exact h
      · obtain rfl : j = j' := by omega
        exfalso
        have hjn : j < n := hj
        have hk := lane_blocked (decide (j = 0)) (decide (j = n)) (mark i j true) (mark i j false) (b j)
          (decide_eq_false (by omega)) (by
          have := hc j hjn
          cases hbj : b j <;> rw [hbj] at this <;> simpa using this)
        obtain ⟨s1, -, -, k1, v1, -⟩ := follow_sound hT hn hi hjn.le 40 [] _ hk (by simp only; omega) (by simp only; omega)
          (fun _ => by omega) (ih hjn.le).2 (by simp)
        obtain ⟨s2, -, -, k2, v2, -⟩ := follow_sound hT hn hi hjn.le 40 s1 _ k1 (by simp only; omega) (by simp only; omega)
          (fun _ => by omega) h' v1
        obtain ⟨s3, -, -, k3, v3, -⟩ := follow_sound hT hn hi hjn.le 40 s2 _ k2
          (by cases b j <;> simp [lane]) (by simp only; omega) (fun _ => by omega) (hb j hjn i hi) v2
        rw [not_clash hT v3] at k3
        exact Bool.false_ne_true k3
  exact absurd (h3 n le_rfl).1 (lt_irrefl _)

end

end Doors.Motion
