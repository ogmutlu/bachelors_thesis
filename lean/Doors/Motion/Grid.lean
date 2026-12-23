import Doors.Motion.TileTable

/-!
# Floors made of tiles
-/

namespace Doors.Motion

open Side

/-- The position of a tile. -/
abbrev Pos := ℕ × ℕ

/-- Moves a cell into a tile. -/
def shiftCell (T : Pos) (p : Cell) : Cell := (7 * T.1 + p.1, 7 * T.2 + p.2)

/-- Moves a border into a tile. -/
def shiftBorder (T : Pos) (b : Border) : Border := ⟨b.vertical, 7 * T.1 + b.x, 7 * T.2 + b.y⟩

/-- Moves a door into a tile. -/
def shiftDoor (T : Pos) (d : Door) : Door := ⟨shiftBorder T d.border, d.side, d.hinge⟩

/-- All borders of the cells of a tile. -/
def boxBorders : List Border :=
  ((List.range 8).flatMap fun x => (List.range 7).map fun y => ⟨true, x, y⟩) ++
    (List.range 7).flatMap fun x => (List.range 8).map fun y => ⟨false, x, y⟩

/-- A border of a cell of the tile. -/
def Border.InTile (b : Border) : Prop := if b.vertical then b.x ≤ 7 ∧ b.y ≤ 6 else b.x ≤ 6 ∧ b.y ≤ 7

theorem mem_boxBorders {b : Border} : b ∈ boxBorders ↔ b.InTile := by
  obtain ⟨v, x, y⟩ := b
  cases v <;> simp [boxBorders, Border.InTile] <;> omega

/-- The borders with a port. -/
def Kind.ports (k : Kind) : List Side := k.ins ++ k.outs

/-- The walls of a tile. -/
def Kind.walls (md : Mode) (k : Kind) : List Border :=
  boxBorders.filter fun b => decide (k.closed md b) && !(k.ports.any fun s => decide (b = borderAt s.port s))

theorem Kind.mem_walls {md : Mode} {k : Kind} {b : Border} : b ∈ k.walls md ↔
    b.InTile ∧ k.closed md b ∧ ∀ s ∈ k.ports, b ≠ borderAt s.port s := by
  simp [Kind.walls, mem_boxBorders]

/-- The positions of the tiles. -/
def positions (W H : ℕ) : List Pos := (List.range W).flatMap fun x => (List.range H).map fun y => (x, y)

theorem mem_positions {W H : ℕ} {T : Pos} : T ∈ positions W H ↔ T.1 < W ∧ T.2 < H := by
  obtain ⟨x, y⟩ := T
  simp [positions]

/-- The floor. -/
def gridFloor (md : Mode) (W H : ℕ) (K : Pos → Kind) (s g : Pos) : Floor where
  doors := (positions W H).flatMap fun T => ((K T).doors md).map (shiftDoor T)
  walls := (positions W H).flatMap fun T => ((K T).walls md).map (shiftBorder T)
  start := shiftCell s (3, 3)
  target := shiftCell g (3, 3)

/-- `T'` is the neighbour of `T` at the side `t`. -/
def Next (T : Pos) (t : Side) (T' : Pos) : Prop :=
  match t with
  | D => T'.1 = T.1 ∧ T'.2 + 1 = T.2 | U => T'.1 = T.1 ∧ T'.2 = T.2 + 1
  | L => T'.1 + 1 = T.1 ∧ T'.2 = T.2 | R => T'.1 = T.1 + 1 ∧ T'.2 = T.2

theorem Next.unique {T T' T'' : Pos} {t : Side} (h : Next T t T') (h' : Next T t T'') : T' = T'' := by
  cases t <;> simp only [Next] at h h' <;> exact Prod.ext (by omega) (by omega)

theorem Next.ne {T T' : Pos} {t : Side} (h : Next T t T') : T' ≠ T := by
  rintro rfl; cases t <;> simp only [Next] at h <;> omega

theorem Next.symm {T T' : Pos} {t : Side} (h : Next T t T') : Next T' t.opp T := by
  cases t <;> simp only [Next, Side.opp] at h ⊢ <;> omega

/-- The conditions on the arrangement of the tiles. -/
structure Layout (W H : ℕ) (K : Pos → Kind) (s g : Pos) : Prop where
  /-- Only used kinds occur. -/
  used : ∀ T, K T ∈ usedKinds
  /-- The start. -/
  start : K s = .start
  /-- The start is on the grid. -/
  start_mem : s ∈ positions W H
  /-- The target. -/
  goal : K g = .goal
  /-- The target is on the grid. -/
  goal_mem : g ∈ positions W H
  /-- Each exit leads to an entrance. -/
  outs : ∀ T ∈ positions W H, ∀ x ∈ (K T).outs, ∃ T' ∈ positions W H, Next T x T' ∧ x.opp ∈ (K T').ins
  /-- No entrance is at the outer boundary. -/
  ins : ∀ T ∈ positions W H, ∀ x ∈ (K T).ins, ∃ T' ∈ positions W H, Next T x T'

/-! ### Arithmetic of tiles -/

/-- A cell of a tile. -/
def InCell (p : Cell) : Prop := p.1 < 7 ∧ p.2 < 7

theorem shiftCell_inj {T T' : Pos} {p p' : Cell} (h : InCell p) (h' : InCell p')
    (e : shiftCell T p = shiftCell T' p') : T = T' ∧ p = p' := by
  simp only [shiftCell, Prod.mk.injEq, InCell] at *
  exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩

theorem shiftBorder_inj {T T' : Pos} {b b' : Border} (h : b.Inner) (h' : b'.InTile)
    (e : shiftBorder T b = shiftBorder T' b') : T = T' ∧ b = b' := by
  obtain ⟨v, x, y⟩ := b
  obtain ⟨v', x', y'⟩ := b'
  simp only [shiftBorder, Border.mk.injEq] at e
  obtain ⟨rfl, e1, e2⟩ := e
  cases v <;> simp only [Border.Inner, Border.InTile, Bool.false_eq_true, ite_false, ite_true] at h h' <;>
    exact ⟨Prod.ext (by omega) (by omega), by simp only [Border.mk.injEq, true_and]; omega⟩

theorem Border.Inner.inTile {b : Border} (h : b.Inner) : b.InTile := by
  unfold Border.Inner at h; unfold Border.InTile; split at h <;> simp_all <;> omega

theorem port_inCell (t : Side) : InCell t.port := by cases t <;> simp [InCell, port]

theorem Between.shift {b : Border} {c c' : Cell} (T : Pos) (h : Between b c c') :
    Between (shiftBorder T b) (shiftCell T c) (shiftCell T c') := by
  rcases h with h | h <;> cases h
  · exact .inl (.vertical _ _)
  · exact .inl (.horizontal _ _)
  · exact .inr (.vertical _ _)
  · exact .inr (.horizontal _ _)

theorem OpensInto.shift {d : Door} {c : Cell} {b : Border} (T : Pos) (h : OpensInto d c b) :
    OpensInto (shiftDoor T d) (shiftCell T c) (shiftBorder T b) := by
  obtain ⟨X, Y⟩ := T
  cases h with
  | right x y h =>
    have := OpensInto.right (7 * X + x) (7 * Y + y) h
    simpa only [shiftDoor, shiftCell, shiftBorder, Nat.add_assoc] using this
  | left x y h =>
    have := OpensInto.left (7 * X + x) (7 * Y + y) h
    simpa only [shiftDoor, shiftCell, shiftBorder, Nat.add_assoc] using this
  | up x y h =>
    have := OpensInto.up (7 * X + x) (7 * Y + y) h
    simpa only [shiftDoor, shiftCell, shiftBorder, Nat.add_assoc] using this
  | down x y h =>
    have := OpensInto.down (7 * X + x) (7 * Y + y) h
    simpa only [shiftDoor, shiftCell, shiftBorder, Nat.add_assoc] using this

/-- The cells at an inner border are in the tile. -/
theorem between_inner {T : Pos} {b : Border} {c c' : Cell} (hb : b.Inner) (h : Between (shiftBorder T b) c c') :
    ∃ q q', c = shiftCell T q ∧ c' = shiftCell T q' ∧ InCell q ∧ InCell q' ∧ Between b q q' := by
  obtain ⟨v, x, y⟩ := b
  cases v
  · simp only [Border.Inner, Bool.false_eq_true, ite_false] at hb
    obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    have hq : InCell (x, y) := ⟨by simp only; omega, by simp only; omega⟩
    have hq' : InCell (x, y + 1) := ⟨by simp only; omega, by simp only; omega⟩
    have k := Between.shift T (.inl (.horizontal x y) : Between ⟨false, x, y + 1⟩ (x, y) (x, y + 1))
    rcases k.unique h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl, hq, hq', .inl (.horizontal x y)⟩
    · exact ⟨_, _, rfl, rfl, hq', hq, .inr (.horizontal x y)⟩
  · simp only [Border.Inner, ite_true] at hb
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    have hq : InCell (x, y) := ⟨by simp only; omega, by simp only; omega⟩
    have hq' : InCell (x + 1, y) := ⟨by simp only; omega, by simp only; omega⟩
    have k := Between.shift T (.inl (.vertical x y) : Between ⟨true, x + 1, y⟩ (x, y) (x + 1, y))
    rcases k.unique h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl, hq, hq', .inl (.vertical x y)⟩
    · exact ⟨_, _, rfl, rfl, hq', hq, .inr (.vertical x y)⟩

theorem between_cases {b : Border} {x y : ℕ} {c' : Cell} (h : Between b (x, y) c') :
    (((b = ⟨true, x + 1, y⟩ ∧ c' = (x + 1, y)) ∨ (b = ⟨false, x, y + 1⟩ ∧ c' = (x, y + 1))) ∨
      (x ≠ 0 ∧ b = ⟨true, x, y⟩ ∧ c' = (x - 1, y))) ∨ (y ≠ 0 ∧ b = ⟨false, x, y⟩ ∧ c' = (x, y - 1)) := by
  rcases h with h | h <;> cases h <;> simp

/-- A step to a neighbouring cell stays in the tile or leaves it at a side. -/
theorem step_cases {T : Pos} {p : Cell} {b : Border} {c' : Cell} (hp : InCell p) (h : Between b (shiftCell T p) c') :
    (∃ lb p', b = shiftBorder T lb ∧ c' = shiftCell T p' ∧ InCell p' ∧ lb.Inner ∧ Between lb p p') ∨
      ∃ t T' p', Next T t T' ∧ b = shiftBorder T (borderAt p t) ∧ c' = shiftCell T' p' ∧ InCell p' ∧
        (borderAt p t).InTile ∧ ¬ (borderAt p t).Inner ∧ (p = t.port → p' = t.opp.port) := by
  obtain ⟨x, y⟩ := p
  simp only [InCell] at hp
  rcases between_cases h with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨h0, rfl, rfl⟩) | ⟨h0, rfl, rfl⟩
  · by_cases hx : x = 6
    · subst hx
      refine .inr ⟨R, (T.1 + 1, T.2), (0, y), ⟨rfl, rfl⟩, rfl, ?_, ⟨by simp, hp.2⟩, ?_, ?_, ?_⟩
      · simp only [shiftCell, Prod.mk.injEq, and_true]; omega
      · simp only [borderAt, Border.InTile, ite_true]; omega
      · simp only [borderAt, Border.Inner, ite_true]; omega
      · simp [port, opp]
    · refine .inl ⟨⟨true, x + 1, y⟩, (x + 1, y), rfl, rfl, ⟨by simp only; omega, hp.2⟩, ?_, .inl (.vertical x y)⟩
      simp only [Border.Inner, ite_true]; omega
  · by_cases hy : y = 6
    · subst hy
      refine .inr ⟨U, (T.1, T.2 + 1), (x, 0), ⟨rfl, rfl⟩, rfl, ?_, ⟨hp.1, by simp⟩, ?_, ?_, ?_⟩
      · simp only [shiftCell, Prod.mk.injEq, true_and]; omega
      · simp only [borderAt, Border.InTile, Bool.false_eq_true, ite_false]; omega
      · simp only [borderAt, Border.Inner, Bool.false_eq_true, ite_false]; omega
      · simp [port, opp]
    · refine .inl ⟨⟨false, x, y + 1⟩, (x, y + 1), rfl, rfl, ⟨hp.1, by simp only; omega⟩, ?_, .inl (.horizontal x y)⟩
      simp only [Border.Inner, Bool.false_eq_true, ite_false]; omega
  · · have h0 : 7 * T.1 + x ≠ 0 := h0
      by_cases hx : x = 0
      · subst hx
        refine .inr ⟨L, (T.1 - 1, T.2), (6, y), ⟨by simp only; omega, rfl⟩, rfl, ?_, ⟨by simp, hp.2⟩, ?_, ?_, ?_⟩
        · simp only [shiftCell, Prod.mk.injEq, and_true]; omega
        · simp only [borderAt, Border.InTile, ite_true]; omega
        · simp only [borderAt, Border.Inner, ite_true]; omega
        · simp [port, opp]
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
        refine .inl ⟨⟨true, x + 1, y⟩, (x, y), rfl, rfl, ⟨by simp only; omega, hp.2⟩, ?_, .inr (.vertical x y)⟩
        simp only [Border.Inner, ite_true]; omega
  · · have h0 : 7 * T.2 + y ≠ 0 := h0
      by_cases hy : y = 0
      · subst hy
        refine .inr ⟨D, (T.1, T.2 - 1), (x, 6), ⟨rfl, by simp only; omega⟩, rfl, ?_, ⟨hp.1, by simp⟩, ?_, ?_, ?_⟩
        · simp only [shiftCell, Prod.mk.injEq, true_and]; omega
        · simp only [borderAt, Border.InTile, Bool.false_eq_true, ite_false]; omega
        · simp only [borderAt, Border.Inner, Bool.false_eq_true, ite_false]; omega
        · simp [port, opp]
      · obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy
        refine .inl ⟨⟨false, x, y + 1⟩, (x, y), rfl, rfl, ⟨hp.1, by simp only; omega⟩, ?_, .inr (.horizontal x y)⟩
        simp only [Border.Inner, Bool.false_eq_true, ite_false]; omega

/-- A cell whose border at a side is a port border is the port. -/
theorem port_of_border {p : Cell} {t t' : Side} (hp : InCell p) (h1 : ¬ (borderAt p t).Inner)
    (h : borderAt p t = borderAt t'.port t') : t = t' ∧ p = t.port := by
  obtain ⟨x, y⟩ := p
  simp only [InCell] at hp
  cases t <;> cases t' <;> simp only [borderAt, port, Border.mk.injEq, Border.Inner, Bool.false_eq_true, ite_false,
    ite_true, reduceCtorEq, false_and, true_and, Prod.mk.injEq] at h h1 ⊢ <;> first | omega | (simp_all; done)

theorem portBorder_not_inner (t : Side) : ¬ (borderAt t.port t).Inner := by cases t <;> decide

/-! ### The doors and walls of the floor -/

variable {md : Mode} {W H : ℕ} {K : Pos → Kind} {s g : Pos}

theorem mem_doors {d : Door} : d ∈ (gridFloor md W H K s g).doors ↔
    ∃ T ∈ positions W H, ∃ l ∈ (K T).doors md, d = shiftDoor T l := by
  simp [gridFloor, eq_comm]

theorem mem_walls {b : Border} : b ∈ (gridFloor md W H K s g).walls ↔
    ∃ T ∈ positions W H, ∃ l ∈ (K T).walls md, b = shiftBorder T l := by
  simp [gridFloor, eq_comm]

/-- The doors of a used tile have an inner threshold and swing to an inner border. -/
theorem door_facts (hu : ∀ T, K T ∈ usedKinds) {T : Pos} {l : Door} (hl : l ∈ (K T).doors md) : l.border.Inner ∧
    ∃ e b, OpensInto l e b ∧ b.Inner ∧ InCell e := by
  obtain ⟨h1, o, h2, h3, h4, h5⟩ := (doors_inner md _ (hu T)).1 l hl
  refine ⟨h1, o.1, o.2, opening_iff.1 h2, h3, ?_⟩
  simp only [InCell]; omega

theorem shiftDoor_inj (hu : ∀ T, K T ∈ usedKinds) {T T' : Pos} {l l' : Door} (hl : l ∈ (K T).doors md)
    (hl' : l' ∈ (K T').doors md) (e : shiftDoor T l = shiftDoor T' l') : T = T' ∧ l = l' := by
  have e1 := congrArg Door.border e
  obtain ⟨h1, h2⟩ := shiftBorder_inj (door_facts hu hl).1 (door_facts hu hl').1.inTile e1
  refine ⟨h1, ?_⟩
  obtain ⟨b, a, h⟩ := l
  obtain ⟨b', a', h'⟩ := l'
  simp only [shiftDoor, Door.mk.injEq] at e h2 ⊢
  exact ⟨h2, e.2⟩

theorem opens_shift (hu : ∀ T, K T ∈ usedKinds) {T : Pos} {l : Door} (hl : l ∈ (K T).doors md) {e : Cell} {b : Border}
    (h : OpensInto (shiftDoor T l) e b) :
    ∃ e' b', OpensInto l e' b' ∧ e = shiftCell T e' ∧ b = shiftBorder T b' ∧ b'.Inner ∧ InCell e' := by
  obtain ⟨-, e', b', h1, h2, h3⟩ := door_facts hu hl
  obtain ⟨r1, r2⟩ := h.unique (h1.shift T)
  exact ⟨e', b', h1, r1, r2, h2, h3⟩

/-- The open doors of the floor, tile by tile. -/
structure Link (md : Mode) (K : Pos → Kind) (O : List Door) (ω : Pos → List Door) : Prop where
  /-- The lists agree. -/
  iff : ∀ d, d ∈ O ↔ ∃ T, ∃ l ∈ ω T, d = shiftDoor T l
  /-- They contain doors of the tiles. -/
  sub : ∀ T, ∀ l ∈ ω T, l ∈ (K T).doors md

theorem Link.mem_iff (hu : ∀ T, K T ∈ usedKinds) {O : List Door} {ω : Pos → List Door} (h : Link md K O ω) {T : Pos}
    {l : Door} (hl : l ∈ (K T).doors md) : shiftDoor T l ∈ O ↔ l ∈ ω T := by
  rw [h.iff]
  constructor
  · rintro ⟨T', l', h1, h2⟩
    obtain ⟨rfl, rfl⟩ := shiftDoor_inj hu hl (h.sub T' l' h1) h2
    exact h1
  · intro h1; exact ⟨T, l, h1, rfl⟩

theorem Link.occ (hu : ∀ T, K T ∈ usedKinds) {O : List Door} {ω : Pos → List Door} (h : Link md K O ω) {T : Pos}
    (hT : T ∈ positions W H) {b : Border} (hb : Occ ((K T).doors md) (ω T) b) :
    Occ (gridFloor md W H K s g).doors O (shiftBorder T b) := by
  obtain ⟨l, hl, h1⟩ := hb
  refine ⟨shiftDoor T l, mem_doors.2 ⟨T, hT, l, hl, rfl⟩, ?_⟩
  rw [h.mem_iff hu hl]
  rcases h1 with ⟨h1, c, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, _, h2.shift T⟩
  · exact .inr ⟨h1, by rw [← h2]; rfl⟩

theorem not_closed_inner (hu : ∀ T, K T ∈ usedKinds) {T : Pos} {b : Border} (h : ¬ (K T).closed md b) : b.Inner := by
  by_contra hb
  refine h ⟨fun h1 => hb ((doors_inner md _ (hu T)).2.2.2 b h1), ?_⟩
  rintro d hd rfl
  exact hb (door_facts hu hd).1

/-- **A step of the agent** is a step inside its tile, or it leaves the tile through a port. -/
theorem local_or_exit (hu : ∀ T, K T ∈ usedKinds) {O O' : List Door} {ω : Pos → List Door} (hL : Link md K O ω)
    {T : Pos} (hT : T ∈ positions W H) {p c' : Cell} (hp : InCell p)
    (h : LStep (· ∈ (gridFloor md W H K s g).walls) (gridFloor md W H K s g).doors (acts md)
      (shiftCell T p, O) (c', O')) :
    (∃ p' L, c' = shiftCell T p' ∧ InCell p' ∧ LStep ((K T).closed md) ((K T).doors md) (acts md) (p, ω T) (p', L) ∧
        Link md K O' (Function.update ω T L)) ∨
      O' = O ∧ ∃ t T', t ∈ (K T).ports ∧ p = t.port ∧ Next T t T' ∧ c' = shiftCell T' t.opp.port := by
  cases h with
  | walk h1 h2 h3 =>
    rcases step_cases hp h1 with ⟨lb, p', rfl, rfl, hp', hi, hb⟩ | ⟨t, T', p', hn, rfl, rfl, hp', hi, hni, hq⟩
    · refine .inl ⟨p', ω T, rfl, hp', .walk hb ?_ fun ho => h3 (hL.occ hu hT ho), by simpa using hL⟩
      intro hc
      refine h2 (mem_walls.2 ⟨T, hT, lb, Kind.mem_walls.2 ⟨hi.inTile, hc, ?_⟩, rfl⟩)
      rintro t - rfl
      exact portBorder_not_inner t hi
    · refine .inr ⟨rfl, ?_⟩
      have hc : (K T).closed md (borderAt p t) := by
        by_contra hc; exact hni (not_closed_inner hu hc)
      have : ∃ t' ∈ (K T).ports, borderAt p t = borderAt t'.port t' := by
        by_contra hx
        push Not at hx
        exact h2 (mem_walls.2 ⟨T, hT, _, Kind.mem_walls.2 ⟨hi, hc, hx⟩, rfl⟩)
      obtain ⟨t', ht', e⟩ := this
      obtain ⟨rfl, e2⟩ := port_of_border hp hni e
      exact ⟨t, T', ht', e2, hn, by rw [hq e2]⟩
  | open_ h1 h2 h3 h4 h5 h6 =>
    obtain ⟨T', hT', l, hl, rfl⟩ := mem_doors.1 h1
    obtain ⟨q, q', e1, rfl, hq, hq', hb⟩ := between_inner (door_facts hu hl).1 h3
    obtain ⟨rfl, rfl⟩ := shiftCell_inj hp hq e1
    obtain ⟨e', b', o1, rfl, rfl, o2, o3⟩ := opens_shift hu hl h4
    refine .inl ⟨p, l :: ω T, rfl, hp, .open_ hl (fun h => h2 ((hL.mem_iff hu hl).2 h)) hb o1
      (fun ho => h5 (hL.occ hu hT ho)) ?_, ?_, ?_⟩
    · rcases h6 with ⟨e, h⟩ | ⟨e, h⟩
      · exact .inl ⟨(shiftCell_inj o3 hq' e).2, h⟩
      · exact .inr ⟨(shiftCell_inj o3 hp e).2, h⟩
    · intro d
      rw [List.mem_cons, hL.iff]
      constructor
      · rintro (rfl | ⟨T'', l', k1, rfl⟩)
        · exact ⟨T, l, by simp, rfl⟩
        · by_cases hTT : T'' = T
          · subst hTT; exact ⟨T'', l', by rw [Function.update_self]; exact List.mem_cons_of_mem _ k1, rfl⟩
          · exact ⟨T'', l', by rw [Function.update_of_ne hTT]; exact k1, rfl⟩
      · rintro ⟨T'', l', h1, rfl⟩
        by_cases hTT : T'' = T
        · subst hTT
          rw [Function.update_self] at h1
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact .inl rfl
          · exact .inr ⟨_, _, h1, rfl⟩
        · rw [Function.update_of_ne hTT] at h1
          exact .inr ⟨_, _, h1, rfl⟩
    · intro T'' l' h1
      by_cases hTT : T'' = T
      · subst hTT
        rw [Function.update_self] at h1
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact hl
        · exact hL.sub _ _ h1
      · rw [Function.update_of_ne hTT] at h1
        exact hL.sub _ _ h1

end Doors.Motion
