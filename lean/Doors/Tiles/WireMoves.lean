import Doors.Tiles.Moves

/-!
# Turning wires around

The direction of a wire can be changed by turning its doors one after the other, starting at the end
towards which the doors open. During this process the doors at both ends of the wire open into the
end tiles. This is the behaviour of an edge in asynchronous constraint logic: while it is being turned
it points into neither of its vertices.

Conversely, moves of doors give turns of wires, if the direction of a wire is read off its first door.
-/

namespace Doors.Tiles

open Relation

/-! ### General facts about tiles -/

theorem allowed_nand {E : List Seg} {N : List (ℕ × ℕ)} {p : ℕ × ℕ} (hN : p ∈ N) {S : Side → Bool} :
    (tileKey E N p).allowed S = true ↔ ∃ s, (tileKey E N p).ports s = true ∧ S s = false := by
  have h0 (s : Side) : Four.get (false, false, false, false) s = false := by cases s <;> rfl
  simp only [tileKey, ite_eq_left hN, Key.allowed, ite_true, List.any_eq_true, Key.ports, h0,
    Bool.or_false, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, mem_sides s, h⟩⟩

theorem allowed_split {E : List Seg} {N : List (ℕ × ℕ)} {p : ℕ × ℕ} (hN : p ∉ N) {S : Side → Bool} :
    (tileKey E N p).allowed S = true ↔ ¬ ((∃ s, (signSides E true p).get s = true ∧ S s = true) ∧
      ∃ s, (signSides E false p).get s = true ∧ S s = true) := by
  simp only [tileKey, ite_eq_right hN, Key.allowed, Bool.false_eq_true, ite_false, Bool.not_eq_true',
    ← Bool.not_eq_true, Bool.and_eq_true, List.any_eq_true]
  refine not_congr (and_congr ?_ ?_) <;>
    exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, mem_sides s, h⟩⟩

/-- Wires whose tiles are given by the segments `E` and the list `N`. -/
structure WireTiles (ℳ : MovingTiles) {m : ℕ} (path : Fin m → List (ℕ × ℕ)) (E : List Seg)
    (N T : List (ℕ × ℕ)) : Prop extends Wires path where
  ok : SegsOK ℳ.toTileSet E N T
  ports : ∀ x s, (tileKey E N x).ports s = true ↔ HasPort path x s
  inside : ∀ x, Inside path x → x ∈ N

/-- The door `j` of a wire lies between its tiles `j` and `j + 1`. If the first `k i` doors of the
wire `i` open towards its first tile and the others towards its last tile, then this says whether the
door at the side `s` of `x` opens into `x`. -/
def CutPoints {m : ℕ} (path : Fin m → List (ℕ × ℕ)) (k : Fin m → ℕ) (x : ℕ × ℕ) (s : Side) : Prop :=
  ∃ i y j, Next x s y ∧ (((path i)[j]? = some x ∧ (path i)[j + 1]? = some y ∧ j < k i) ∨
    ((path i)[j + 1]? = some x ∧ (path i)[j]? = some y ∧ k i ≤ j))

open Classical in
/-- `CutPoints` as a Boolean function. -/
noncomputable def cut {m : ℕ} (path : Fin m → List (ℕ × ℕ)) (k : Fin m → ℕ) (x : ℕ × ℕ) (s : Side) :
    Bool := decide (CutPoints path k x s)

theorem cut_iff {m : ℕ} {path : Fin m → List (ℕ × ℕ)} {k : Fin m → ℕ} {x : ℕ × ℕ} {s : Side} :
    cut path k x s = true ↔ CutPoints path k x s := by
  unfold cut; exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- All doors of a wire open to the same end: `true` is the first tile. -/
def full {m : ℕ} (path : Fin m → List (ℕ × ℕ)) (c : Fin m → Bool) (i : Fin m) : ℕ :=
  if c i then (path i).length - 1 else 0

/-- The conditions of the end tiles for given directions of the wires. -/
def LegalDirs {m : ℕ} (path : Fin m → List (ℕ × ℕ)) (E : List Seg) (N : List (ℕ × ℕ))
    (c : Fin m → Bool) : Prop :=
  ∀ x, ¬ Inside path x → (tileKey E N x).allowed (cut path (full path c) x) = true

/-- One wire is turned around. -/
def TurnStep {m : ℕ} (path : Fin m → List (ℕ × ℕ)) (E : List Seg) (N : List (ℕ × ℕ))
    (c c' : Fin m → Bool) : Prop :=
  LegalDirs path E N c ∧ LegalDirs path E N c' ∧ ∃ i, c' = Function.update c i (!c i)

namespace WireTiles

variable {ℳ : MovingTiles} {m : ℕ} {path : Fin m → List (ℕ × ℕ)} {E : List Seg} {N T : List (ℕ × ℕ)}
  (W : WireTiles ℳ path E N T)
include W

theorem cut_first {k : Fin m → ℕ} {i : Fin m} {j : ℕ} {x y : ℕ × ℕ} {s : Side}
    (h1 : (path i)[j]? = some x) (h2 : (path i)[j + 1]? = some y) (hs : Next x s y) :
    cut path k x s = true ↔ j < k i := by
  rw [cut_iff]
  constructor
  · rintro ⟨i', y', j', hs', ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ <;> obtain rfl := hs.unique hs'
    · obtain rfl := W.wire_unique (.inl ⟨j, h1, h2⟩) (.inl ⟨j', a, b⟩)
      rwa [idx_unique (W.nodup i) h1 a]
    · obtain rfl := W.wire_unique (.inl ⟨j, h1, h2⟩) (.inr ⟨j', b, a⟩)
      exact (W.adj_asymm ⟨j, h1, h2⟩ ⟨j', b, a⟩).elim
  · exact fun h => ⟨i, y, j, hs, .inl ⟨h1, h2, h⟩⟩

theorem cut_last {k : Fin m → ℕ} {i : Fin m} {j : ℕ} {x y : ℕ × ℕ} {s : Side}
    (h1 : (path i)[j]? = some x) (h2 : (path i)[j + 1]? = some y) (hs : Next y s x) :
    cut path k y s = true ↔ k i ≤ j := by
  rw [cut_iff]
  constructor
  · rintro ⟨i', y', j', hs', ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ <;> obtain rfl := hs.unique hs'
    · obtain rfl := W.wire_unique (.inl ⟨j, h1, h2⟩) (.inr ⟨j', a, b⟩)
      exact (W.adj_asymm ⟨j, h1, h2⟩ ⟨j', a, b⟩).elim
    · obtain rfl := W.wire_unique (.inl ⟨j, h1, h2⟩) (.inl ⟨j', b, a⟩)
      rwa [idx_unique (W.nodup i) h1 b]
  · exact fun h => ⟨i, x, j, hs, .inr ⟨h2, h1, h⟩⟩

/-- A port belongs to a door of a wire. -/
theorem port_cases {x : ℕ × ℕ} {s : Side} (h : (tileKey E N x).ports s = true) :
    ∃ i y j, Next x s y ∧ (((path i)[j]? = some x ∧ (path i)[j + 1]? = some y) ∨
      ((path i)[j]? = some y ∧ (path i)[j + 1]? = some x)) := by
  obtain ⟨i, y, hs, ⟨j, a, b⟩ | ⟨j, a, b⟩⟩ := (W.ports x s).1 h
  exacts [⟨i, y, j, hs, .inl ⟨a, b⟩⟩, ⟨i, y, j, hs, .inr ⟨a, b⟩⟩]

theorem cut_consistent (k : Fin m → ℕ) :
    World.Consistent (fun p => (tileKey E N p).ports) (cut path k) := by
  intro x s y hs hp
  obtain ⟨i, y', j, hs', ⟨a, b⟩ | ⟨a, b⟩⟩ := W.port_cases hp <;> obtain rfl := hs.unique hs'
  · rw [Bool.eq_iff_iff, W.cut_first a b hs, Bool.not_eq_true', ← Bool.not_eq_true,
      W.cut_last a b hs.symm]; omega
  · rw [Bool.eq_iff_iff, W.cut_last a b hs, Bool.not_eq_true', ← Bool.not_eq_true,
      W.cut_first a b hs.symm]; omega

/-- No tile inside a wire has both ports open into it. -/
theorem cut_inside (k : Fin m → ℕ) {x : ℕ × ℕ} (hx : Inside path x) :
    (tileKey E N x).allowed (cut path k x) = true := by
  rw [allowed_nand (W.inside x hx)]
  obtain ⟨i, j, hj, h0, h1⟩ := hx
  obtain ⟨s, t, y, z, -, hs, ht, hy, hz, hports⟩ := W.toWires.inside_ports hj h0 h1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [Nat.succ_sub_one] at hy
  by_cases hk : k i ≤ j
  · refine ⟨t, (W.ports x t).2 ((hports t).2 (.inr rfl)), ?_⟩
    rw [← Bool.not_eq_true, W.cut_first hj hz ht]; omega
  · refine ⟨s, (W.ports x s).2 ((hports s).2 (.inl rfl)), ?_⟩
    rw [← Bool.not_eq_true, W.cut_last hy hj hs]; exact hk

theorem allowed_cut {k : Fin m → ℕ}
    (h : ∀ x, ¬ Inside path x → (tileKey E N x).allowed (cut path k x) = true) :
    Allowed E N (cut path k) :=
  ⟨W.cut_consistent k, fun x => by
    by_cases hx : Inside path x
    exacts [W.cut_inside k hx, h x hx]⟩

/-! ### From turns of wires to moves of doors -/

/-- Turning one door of a wire. -/
theorem flip_door {k : Fin m → ℕ} {i : Fin m} {K : ℕ} (hK : K + 1 < (path i).length)
    (h : Allowed E N (cut path (Function.update k i (K + 1))))
    (h' : Allowed E N (cut path (Function.update k i K))) :
    ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T))
      (resting ℳ E N (cut path (Function.update k i (K + 1))))
      (resting ℳ E N (cut path (Function.update k i K))) := by
  have hx : (path i)[K]? = some ((path i)[K]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hy : (path i)[K + 1]? = some ((path i)[K + 1]) := List.getElem?_eq_getElem hK
  obtain ⟨s, hs⟩ := W.unit i _ _ ⟨K, hx, hy⟩
  refine resting_flip W.ok h h' hs ((W.ports _ s).2 ⟨i, _, hs, .inl ⟨K, hx, hy⟩⟩) ?_ ?_ ?_
  · rw [W.cut_first hx hy hs, Function.update_self]; omega
  · rw [← Bool.not_eq_true, W.cut_first hx hy hs, Function.update_self]; omega
  · intro r t h1 h2 hp
    obtain ⟨i', y', j, hs', ⟨a, b⟩ | ⟨a, b⟩⟩ := W.port_cases hp
    · rw [Bool.eq_iff_iff, W.cut_first a b hs', W.cut_first a b hs']
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self, Function.update_self]
        have : j ≠ K := by
          rintro rfl
          obtain rfl := Option.some.inj (a.symm.trans hx)
          obtain rfl := Option.some.inj (b.symm.trans hy)
          exact h1 (by rw [hs'.side_unique hs])
        omega
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    · rw [Bool.eq_iff_iff, W.cut_last a b hs', W.cut_last a b hs']
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self, Function.update_self]
        have : j ≠ K := by
          rintro rfl
          obtain rfl := Option.some.inj (a.symm.trans hx)
          obtain rfl := Option.some.inj (b.symm.trans hy)
          exact h2 (by rw [hs'.side_unique hs.symm])
        omega
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]

/-- Turning a wire around, from its first to its last tile. -/
theorem turn_forward {c : Fin m → Bool} {i : Fin m} (hc : c i = true) (h : LegalDirs path E N c)
    (h' : LegalDirs path E N (Function.update c i false)) :
    ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T)) (resting ℳ E N (cut path (full path c)))
      (resting ℳ E N (cut path (full path (Function.update c i false)))) := by
  have hl := W.long i
  have e1 : full path c = Function.update (full path c) i ((path i).length - 1) := by
    rw [eq_comm, Function.update_eq_self_iff]; simp [full, hc]
  have e2 : full path (Function.update c i false) = Function.update (full path c) i 0 := by
    funext i'
    by_cases hi : i' = i
    · subst hi; simp [full]
    · simp [full, Function.update_of_ne hi]
  -- every intermediate state is allowed
  have ok : ∀ K, K < (path i).length → Allowed E N (cut path (Function.update (full path c) i K)) := by
    intro K hK
    refine W.allowed_cut fun x hx => ?_
    by_cases hlast : (path i)[(path i).length - 1]? = some x
    · refine Key.allowed_mono _ (fun s hp hcut => ?_) (h' x hx)
      rw [e2]
      obtain ⟨i', y, j, hs, ⟨a, b⟩ | ⟨a, b⟩⟩ := W.port_cases hp
      · rw [W.cut_first a b hs] at hcut ⊢
        by_cases hi : i' = i
        · subst hi
          have := idx_unique (W.nodup _) a hlast
          have := idx_lt b; omega
        · rw [Function.update_of_ne hi] at hcut ⊢; exact hcut
      · rw [W.cut_last a b hs] at hcut ⊢
        by_cases hi : i' = i
        · subst hi; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hi] at hcut ⊢; exact hcut
    · refine Key.allowed_mono _ (fun s hp hcut => ?_) (h x hx)
      rw [e1]
      obtain ⟨i', y, j, hs, ⟨a, b⟩ | ⟨a, b⟩⟩ := W.port_cases hp
      · rw [W.cut_first a b hs] at hcut ⊢
        by_cases hi : i' = i
        · subst hi; rw [Function.update_self]; have := idx_lt b; omega
        · rw [Function.update_of_ne hi] at hcut ⊢; exact hcut
      · rw [W.cut_last a b hs] at hcut ⊢
        by_cases hi : i' = i
        · subst hi
          -- `x` is neither inside the wire nor its last tile, so no door leads to it
          exfalso
          have hj := idx_lt b
          by_cases hj' : j + 1 + 1 < (path i').length
          · exact hx ⟨i', j + 1, b, by omega, hj'⟩
          · exact hlast (by rw [← b]; congr 1; omega)
        · rw [Function.update_of_ne hi] at hcut ⊢; exact hcut
  have chain : ∀ K, K < (path i).length →
      ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T))
        (resting ℳ E N (cut path (Function.update (full path c) i K)))
        (resting ℳ E N (cut path (Function.update (full path c) i 0))) := by
    intro K
    induction K with
    | zero => exact fun _ => .refl
    | succ K ih => exact fun hK => (W.flip_door hK (ok _ hK) (ok K (by omega))).trans (ih (by omega))
  rw [e2]
  conv_lhs => rw [e1]
  exact chain _ (by omega)

theorem gsteps_of_turn {c c' : Fin m → Bool} (h : TurnStep path E N c c') :
    ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T)) (resting ℳ E N (cut path (full path c)))
      (resting ℳ E N (cut path (full path c'))) := by
  obtain ⟨h1, h2, i, rfl⟩ := h
  cases hc : c i
  · -- the reverse of a forward turn
    rw [hc, Bool.not_false] at h2
    have e : Function.update (Function.update c i true) i false = c := by
      rw [Function.update_idem, ← hc, Function.update_eq_self]
    have := W.turn_forward (c := Function.update c i true) (i := i) (by simp) h2 (by rwa [e])
    rw [e] at this
    rw [Bool.not_false]
    exact rtg_symm (fun _ _ => GStep.symm) this
  · rw [hc, Bool.not_true] at h2
    rw [Bool.not_true]
    exact W.turn_forward hc h1 h2

/-- **Turns of wires can be carried out by moves of doors.** -/
theorem gsteps_of_turns {c c' : Fin m → Bool} (h : ReflTransGen (TurnStep path E N) c c') :
    ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T)) (resting ℳ E N (cut path (full path c)))
      (resting ℳ E N (cut path (full path c'))) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (W.gsteps_of_turn h)

theorem legal_resting_cut {c : Fin m → Bool} (h : LegalDirs path E N c) :
    LegalOn ℳ.F.L (doorsOf ℳ.toTileSet E N T) (resting ℳ E N (cut path (full path c))) :=
  legal_resting W.ok (W.allowed_cut h)

/-! ### From moves of doors to turns of wires -/

/-- The direction of the first door of a wire. -/
def FirstOpens {m : ℕ} (F : Frame) (path : Fin m → List (ℕ × ℕ)) (o : Ax → Orientation) (i : Fin m) :
    Prop :=
  ∀ x y s, (path i)[0]? = some x → (path i)[1]? = some y → Next x s y → dirs F o x s = true

open Classical in
/-- The directions of the wires, read off their first doors. -/
noncomputable def readDir {m : ℕ} (F : Frame) (path : Fin m → List (ℕ × ℕ)) (o : Ax → Orientation)
    (i : Fin m) : Bool := decide (FirstOpens F path o i)

theorem readDir_eq {F : Frame} {o : Ax → Orientation} {i : Fin m}
    {x y : ℕ × ℕ} {s : Side} (hx : (path i)[0]? = some x) (hy : (path i)[1]? = some y)
    (hs : Next x s y) : readDir F path o i = dirs F o x s := by
  have : FirstOpens F path o i ↔ dirs F o x s = true := by
    refine ⟨fun h => h x y s hx hy hs, ?_⟩
    rintro h x' y' s' hx' hy' hs'
    obtain rfl := Option.some.inj (hx.symm.trans hx')
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    rwa [hs'.side_unique hs]
  rw [Bool.eq_iff_iff, ← this]
  unfold readDir; exact @decide_eq_true_iff _ (Classical.propDecidable _)

omit W in
theorem exists_door (W : WireTiles ℳ path E N T) (i : Fin m) {j : ℕ} (hj : j + 1 < (path i).length) :
    ∃ x y s, (path i)[j]? = some x ∧ (path i)[j + 1]? = some y ∧ Next x s y ∧
      ℳ.F.shift x (ℳ.F.port s) ∈ doorsOf ℳ.toTileSet E N T := by
  have hx : (path i)[j]? = some ((path i)[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hy : (path i)[j + 1]? = some ((path i)[j + 1]) := List.getElem?_eq_getElem hj
  obtain ⟨s, hs⟩ := W.unit i _ _ ⟨j, hx, hy⟩
  exact ⟨_, _, s, hx, hy, hs, ((world W.ok).mem _).2 ⟨_, .inr ⟨s, (W.ports _ s).2
    ⟨i, _, hs, .inl ⟨j, hx, hy⟩⟩, rfl⟩⟩⟩

theorem allowed_dirs {o : Ax → Orientation} (ho : LegalOn ℳ.F.L (doorsOf ℳ.toTileSet E N T) o)
    (x : ℕ × ℕ) : (tileKey E N x).allowed (dirs ℳ.F o x) = true :=
  (localOK_tile (W.ok.small x) _).1 ⟨fun e => o (ℳ.F.shift x e), fun s _ h => by simpa [dirs] using h,
    ((world W.ok).legal_iff_local o).1 ho x⟩

/-- If the first door of a wire opens away from the first tile, then the last door opens into the last
tile. -/
theorem push {o : Ax → Orientation} (ho : LegalOn ℳ.F.L (doorsOf ℳ.toTileSet E N T) o) {i : Fin m}
    (h : readDir ℳ.F path o i = false) {j : ℕ} {x y : ℕ × ℕ} {s : Side} (hx : (path i)[j]? = some x)
    (hy : (path i)[j + 1]? = some y) (hs : Next x s y) : dirs ℳ.F o y s.opp = true := by
  have hl := W.long i
  obtain ⟨x₀, y₀, s₀, h0, h1, h2, -⟩ := W.exists_door i (j := 0) (by omega)
  rw [W.readDir_eq h0 h1 h2] at h
  refine W.push_through (S := fun x s => dirs ℳ.F o x s = true) (fun x s y h _ => ?_) (fun x hx => ?_)
    h0 h1 h2 (by simp [h]) j x y s hx hy hs
  · rw [dirs_next h]; simp
  · obtain ⟨s, h3, h4⟩ := (allowed_nand (W.inside x hx)).1 (W.allowed_dirs ho x)
    exact ⟨s, (W.ports x s).1 h3, by simp [h4]⟩

theorem legalDirs_readDir {o : Ax → Orientation}
    (ho : LegalOn ℳ.F.L (doorsOf ℳ.toTileSet E N T) o) : LegalDirs path E N (readDir ℳ.F path o) := by
  intro x hx
  refine Key.allowed_mono _ (fun s hp hcut => ?_) (W.allowed_dirs ho x)
  obtain ⟨i, y, j, hs, ⟨a, b⟩ | ⟨a, b⟩⟩ := W.port_cases hp
  · rw [W.cut_first a b hs] at hcut
    have hj := idx_lt b
    have hj0 : j = 0 := by
      by_contra h0; exact hx ⟨i, j, a, by omega, hj⟩
    subst hj0
    rw [← W.readDir_eq a b hs]
    by_contra hc
    simp [full, hc] at hcut
  · rw [W.cut_last a b hs] at hcut
    have hj := idx_lt b
    have hc : readDir ℳ.F path o i = false := by
      by_contra hc
      have hc' : readDir ℳ.F path o i = true := by simpa using hc
      simp only [full, hc', ite_true] at hcut; omega
    have := W.push ho hc a b hs.symm
    have hoo : s.opp.opp = s := by cases s <;> rfl
    rwa [hoo] at this

omit W in
/-- A port door belongs to only two tiles. -/
theorem shift_port_inj {F : Frame} {p p' : ℕ × ℕ} {s s' : Side}
    (h : F.shift p (F.port s) = F.shift p' (F.port s')) :
    (p = p' ∧ s = s') ∨ (Next p s p' ∧ s' = s.opp) := by
  have hL := F.hL; have ha := F.ha; have hK := F.hK
  have hK0 : 0 < F.K := by omega
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  have c1 {a b : ℕ} (h : F.K * a = F.K * b) : a = b := Nat.eq_of_mul_eq_mul_left hK0 h
  have c2 {a b : ℕ} (h : F.K * a = F.K + F.K * b) : a = b + 1 :=
    Nat.eq_of_mul_eq_mul_left hK0 (by rw [h]; ring)
  cases s <;> cases s' <;>
    simp only [Frame.shift, Frame.port, Ax.mk.injEq, reduceCtorEq, false_and, Nat.zero_add,
      Nat.add_left_cancel_iff, true_and] at h <;> obtain ⟨h1, h2⟩ := h
  · exact .inl ⟨Prod.ext (c1 h1) (c1 h2), rfl⟩
  · exact .inr ⟨⟨c2 h1, c1 h2⟩, rfl⟩
  · exact .inr ⟨⟨c2 h1.symm, c1 h2⟩, rfl⟩
  · exact .inl ⟨Prod.ext (c1 h1) (c1 h2), rfl⟩
  · exact .inl ⟨Prod.ext (c1 h1) (c1 h2), rfl⟩
  · exact .inr ⟨⟨c2 h2, c1 h1⟩, rfl⟩
  · exact .inr ⟨⟨c2 h2.symm, c1 h1⟩, rfl⟩
  · exact .inl ⟨Prod.ext (c1 h1) (c1 h2), rfl⟩

theorem readDir_congr {o o' : Ax → Orientation}
    (h : ∀ a ∈ doorsOf ℳ.toTileSet E N T, o a = o' a) : readDir ℳ.F path o = readDir ℳ.F path o' := by
  funext i
  have hl := W.long i
  obtain ⟨x, y, s, h0, h1, h2, hm⟩ := W.exists_door i (j := 0) (by omega)
  rw [W.readDir_eq h0 h1 h2, W.readDir_eq h0 h1 h2, dirs, dirs, h _ hm]

theorem turn_of_gstep {o o' : Ax → Orientation}
    (h : GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T) o o') :
    readDir ℳ.F path o = readDir ℳ.F path o' ∨
      TurnStep path E N (readDir ℳ.F path o) (readDir ℳ.F path o') := by
  obtain ⟨h1, h2, d, h3⟩ := h
  by_cases heq : readDir ℳ.F path o = readDir ℳ.F path o'
  · exact .inl heq
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 heq
    refine .inr ⟨W.legalDirs_readDir h1, W.legalDirs_readDir h2, i, ?_⟩
    -- the first door of the wire `i` is the door that has changed
    have key (i : Fin m) (hi : readDir ℳ.F path o i ≠ readDir ℳ.F path o' i) :
        ∃ x y s, (path i)[0]? = some x ∧ (path i)[1]? = some y ∧ Next x s y ∧
          ℳ.F.shift x (ℳ.F.port s) = d := by
      have hl := W.long i
      obtain ⟨x, y, s, h0, h1, h2, hm⟩ := W.exists_door i (j := 0) (by omega)
      refine ⟨x, y, s, h0, h1, h2, ?_⟩
      by_contra hne
      refine hi ?_
      rw [W.readDir_eq h0 h1 h2, W.readDir_eq h0 h1 h2, dirs, dirs, h3 _ hm hne]
    funext i'
    by_cases hii : i' = i
    · subst hii
      rw [Function.update_self]
      revert hi; cases readDir ℳ.F path o i' <;> cases readDir ℳ.F path o' i' <;> simp
    · rw [Function.update_of_ne hii]
      by_contra hne
      obtain ⟨x, y, s, a1, a2, a3, a4⟩ := key i hi
      obtain ⟨x', y', s', b1, b2, b3, b4⟩ := key i' (Ne.symm hne)
      rcases shift_port_inj (b4.trans a4.symm) with ⟨rfl, rfl⟩ | ⟨hn, rfl⟩
      · obtain rfl := a3.unique b3
        exact hii (W.wire_unique (.inl ⟨0, b1, b2⟩) (.inl ⟨0, a1, a2⟩))
      · obtain rfl := hn.unique b3
        obtain rfl := a3.unique b3.symm
        exact hii (W.wire_unique (.inl ⟨0, b1, b2⟩) (.inr ⟨0, a1, a2⟩))

/-- **Moves of doors give turns of wires.** -/
theorem turns_of_gsteps {o o' : Ax → Orientation}
    (h : ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T)) o o') :
    ReflTransGen (TurnStep path E N) (readDir ℳ.F path o) (readDir ℳ.F path o') := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    rcases W.turn_of_gstep h with h | h
    · rwa [← h]
    · exact ih.tail h

theorem dirs_resting {k : Fin m → ℕ} (h : Allowed E N (cut path k)) {x : ℕ × ℕ} {s : Side}
    (hs : (tileKey E N x).ports s = true) :
    dirs ℳ.F (resting ℳ E N (cut path k)) x s = cut path k x s :=
  ((world W.ok).legal_assemble h.consistent (fun p => (restAt_ok W.ok h p).1) fun p =>
    (restAt_ok W.ok h p).2).2 x s hs

theorem readDir_resting {c : Fin m → Bool} (h : LegalDirs path E N c) :
    readDir ℳ.F path (resting ℳ E N (cut path (full path c))) = c := by
  funext i
  have hl := W.long i
  obtain ⟨x, y, s, h0, h1, h2, -⟩ := W.exists_door i (j := 0) (by omega)
  rw [W.readDir_eq h0 h1 h2, W.dirs_resting (W.allowed_cut h) ((W.ports x s).2
    ⟨i, y, h2, .inl ⟨0, h0, h1⟩⟩), Bool.eq_iff_iff, W.cut_first h0 h1 h2, full]
  split <;> simp_all <;> omega

/-- **Reconfiguration of doors and turns of wires.** -/
theorem gsteps_iff_turns {c c' : Fin m → Bool} (h : LegalDirs path E N c) (h' : LegalDirs path E N c') :
    (∃ o, (∀ a ∈ doorsOf ℳ.toTileSet E N T, o a = resting ℳ E N (cut path (full path c')) a) ∧
      ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T))
        (resting ℳ E N (cut path (full path c))) o) ↔ ReflTransGen (TurnStep path E N) c c' := by
  constructor
  · rintro ⟨o, ho, hr⟩
    have := W.turns_of_gsteps hr
    rwa [W.readDir_resting h, W.readDir_congr ho, W.readDir_resting h'] at this
  · exact fun hr => ⟨_, fun _ _ => rfl, W.gsteps_of_turns hr⟩

/-! ### Turning a chosen door -/

/-- Only the side `s`. -/
def single (s : Side) : Four := Four.of fun t => decide (t = s)

/-- The orientation of the door at the side `s` of an inner tile of a wire when it opens into it. -/
def goalAt (ℳ : MovingTiles) (E : List Seg) (N : List (ℕ × ℕ)) (x : ℕ × ℕ) (s : Side) : Orientation :=
  ℳ.rest (tileKey E N x) (single s) (ℳ.F.port s)

theorem goalAt_side {x : ℕ × ℕ} (hx : Inside path x) {s : Side} (hs : (tileKey E N x).ports s = true) :
    (goalAt ℳ E N x s).side = s.inward := by
  have hS : (tileKey E N x).allowed (single s).get = true := by
    rw [allowed_nand (W.inside x hx)]
    obtain ⟨i, j, hj, h0, h1⟩ := hx
    obtain ⟨a, b, _, _, hab, -, -, -, -, hports⟩ := W.toWires.inside_ports hj h0 h1
    by_cases h : a = s
    · exact ⟨b, (W.ports x b).2 ((hports b).2 (.inr rfl)), by simp [single, ← h, hab.symm]⟩
    · exact ⟨a, (W.ports x a).2 ((hports a).2 (.inl rfl)), by simp [single, h]⟩
  exact (ℳ.rest_ok _ (W.ok.small x) _ hS (fun t ht => by
    obtain rfl : t = s := by simpa [single] using ht
    exact hs)).1 s hs (by simp [single])

/-- The resting state of a door inside a wire. -/
theorem resting_inside {k : Fin m → ℕ} (h : Allowed E N (cut path k)) {x : ℕ × ℕ}
    (hx : Inside path x) {s : Side} (hs : (tileKey E N x).ports s = true)
    (hc : cut path k x s = true) :
    resting ℳ E N (cut path k) (ℳ.F.shift x (ℳ.F.port s)) = goalAt ℳ E N x s := by
  obtain ⟨y, hy⟩ := (world W.ok).next x s hs
  have h1 : cut path k y s.opp = false := by
    have := h.consistent x s y hy hs
    rw [hc] at this; revert this; cases cut path k y s.opp <;> simp
  rw [resting, assemble_port hy hc h1, restAt, goalAt]
  congr 1
  unfold Key.mask single
  congr 1; funext t
  by_cases ht : t = s
  · subst ht; simp [hs, hc]
  · -- the other port of the tile opens outwards
    rw [decide_eq_false ht, Bool.and_eq_false_iff]
    by_contra hcon
    push Not at hcon
    simp only [ne_eq, Bool.not_eq_false] at hcon
    obtain ⟨r, hr, hr'⟩ := (allowed_nand (W.inside x hx)).1 (h.allowed x)
    obtain ⟨i, j, hj, h0, h2⟩ := hx
    obtain ⟨a, b, _, _, -, -, -, -, -, hports⟩ := W.toWires.inside_ports hj h0 h2
    have q1 := (hports s).1 ((W.ports x s).1 hs)
    have q2 := (hports t).1 ((W.ports x t).1 hcon.1)
    have q3 := (hports r).1 ((W.ports x r).1 hr)
    have n1 : r ≠ s := by rintro rfl; rw [hc] at hr'; exact absurd hr' (by decide)
    have n2 : r ≠ t := by rintro rfl; rw [hcon.2] at hr'; exact absurd hr' (by decide)
    rcases q1 with rfl | rfl <;> rcases q2 with rfl | rfl <;> rcases q3 with rfl | rfl <;> simp_all

/-- **Replacement, first case.** A wire that points to its first tile can be turned if and only if its
first door can be moved to the given orientation. -/
theorem replace_first {c : Fin m → Bool} (h : LegalDirs path E N c) {i : Fin m} (hc : c i = true)
    {x y : ℕ × ℕ} {s : Side} (hx : (path i)[0]? = some x) (hy : (path i)[1]? = some y)
    (hs : Next x s y) :
    (∃ o, o (ℳ.F.shift x (ℳ.F.port s)) = goalAt ℳ E N y s.opp ∧
      ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T))
        (resting ℳ E N (cut path (full path c))) o) ↔
      ∃ c', ReflTransGen (TurnStep path E N) c c' ∧ c' i ≠ c i := by
  have hl := W.long i
  have hin : Inside path y := ⟨i, 1, hy, by omega, by omega⟩
  have hp : (tileKey E N y).ports s.opp = true :=
    (W.ports y _).2 ⟨i, x, hs.symm, .inr ⟨0, hx, hy⟩⟩
  constructor
  · rintro ⟨o, ho, hr⟩
    have := W.turns_of_gsteps hr
    rw [W.readDir_resting h] at this
    refine ⟨_, this, ?_⟩
    rw [W.readDir_eq hx hy hs, dirs, ho, W.goalAt_side hin hp, Side.inward_opp, hc]
    simp
  · rintro ⟨c', hr, hc'⟩
    have hf : c' i = false := by rw [hc] at hc'; simpa using hc'
    have hl' : LegalDirs path E N c' := by
      rcases ReflTransGen.cases_tail hr with rfl | ⟨_, _, h⟩
      exacts [h, h.2.1]
    refine ⟨_, ?_, W.gsteps_of_turns hr⟩
    rw [shift_port hs]
    exact W.resting_inside (W.allowed_cut hl') hin hp
      ((W.cut_last hx hy hs.symm).2 (by simp [full, hf]))

/-- **Replacement, second case.** A wire that points to its last tile can be turned if and only if its
last door can be moved to the given orientation. -/
theorem replace_last {c : Fin m → Bool} (h : LegalDirs path E N c) {i : Fin m} (hc : c i = false)
    {j : ℕ} (hj : j + 2 = (path i).length) {x y : ℕ × ℕ} {s : Side} (hx : (path i)[j]? = some x)
    (hy : (path i)[j + 1]? = some y) (hs : Next x s y) :
    (∃ o, o (ℳ.F.shift x (ℳ.F.port s)) = goalAt ℳ E N x s ∧
      ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T))
        (resting ℳ E N (cut path (full path c))) o) ↔
      ∃ c', ReflTransGen (TurnStep path E N) c c' ∧ c' i ≠ c i := by
  have hl := W.long i
  have hin : Inside path x := ⟨i, j, hx, by omega, by omega⟩
  have hp : (tileKey E N x).ports s = true := (W.ports x _).2 ⟨i, y, hs, .inl ⟨j, hx, hy⟩⟩
  constructor
  · rintro ⟨o, ho, hr⟩
    have h1 := W.turns_of_gsteps hr
    rw [W.readDir_resting h] at h1
    refine ⟨_, h1, ?_⟩
    have hlo : LegalOn ℳ.F.L (doorsOf ℳ.toTileSet E N T) o := by
      rcases ReflTransGen.cases_tail hr with rfl | ⟨_, _, h⟩
      exacts [W.legal_resting_cut h, h.2.1]
    rw [hc]
    intro hf
    have h2 := W.push hlo hf hx hy hs
    have h3 : dirs ℳ.F o x s = true := by rw [dirs, ho, W.goalAt_side hin hp]; simp
    rw [dirs_next hs, h2] at h3
    exact absurd h3 (by decide)
  · rintro ⟨c', hr, hc'⟩
    have hf : c' i = true := by rw [hc] at hc'; simpa using hc'
    have hl' : LegalDirs path E N c' := by
      rcases ReflTransGen.cases_tail hr with rfl | ⟨_, _, h⟩
      exacts [h, h.2.1]
    exact ⟨_, W.resting_inside (W.allowed_cut hl') hin hp
      ((W.cut_first hx hy hs).2 (by simp only [full, hf, ite_true]; omega)), W.gsteps_of_turns hr⟩

end WireTiles

end Doors.Tiles
