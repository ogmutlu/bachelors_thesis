import Doors.Motion.GridSound

/-!
# From a path of tiles to a run on the floor
-/

namespace Doors.Motion

open Side

variable {md : Mode} {W H : ℕ} {K : Pos → Kind} {s g : Pos}

/-! ### The floor is a valid instance -/

theorem positions_nodup (W H : ℕ) : (positions W H).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x _ => (List.nodup_range).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine List.nodup_range.imp fun {a b} hab => ?_
  intro x h1 h2
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 h1
  obtain ⟨_, -, h⟩ := List.mem_map.1 h2
  exact hab (Prod.mk.inj h).1.symm

theorem thresholds_nodup (hu : ∀ T, K T ∈ usedKinds) :
    ((gridFloor md W H K s g).doors.map Door.border).Nodup := by
  simp only [gridFloor, List.map_flatMap, List.map_map]
  refine List.nodup_flatMap.2 ⟨fun T _ => ?_, ?_⟩
  · have h := (doors_inner md _ (hu T)).2.1
    have e : ((K T).doors md).map (Door.border ∘ shiftDoor T) = (((K T).doors md).map Door.border).map (shiftBorder T) := by
      rw [List.map_map]; rfl
    rw [e]
    refine h.map_on ?_
    intro a ha b hb hab
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hb
    exact (shiftBorder_inj (door_facts hu hl).1 (door_facts hu hl').1.inTile hab).2
  · refine (positions_nodup W H).imp fun {T T'} hTT => ?_
    intro b h1 h2
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h1
    obtain ⟨l', hl', h⟩ := List.mem_map.1 h2
    exact hTT (shiftBorder_inj (door_facts hu hl').1 (door_facts hu hl).1.inTile h).1.symm

theorem swings_free (hu : ∀ T, K T ∈ usedKinds) : ∀ d ∈ (gridFloor md W H K s g).doors,
    ∀ d' ∈ (gridFloor md W H K s g).doors, ∀ e b, OpensInto d e b → d'.border ≠ b := by
  intro d hd d' hd' e b ho hb
  obtain ⟨T, -, l, hl, rfl⟩ := mem_doors.1 hd
  obtain ⟨T', -, l', hl', rfl⟩ := mem_doors.1 hd'
  obtain ⟨e', b', o1, -, rfl, o2, -⟩ := opens_shift hu hl ho
  obtain ⟨rfl, h⟩ := shiftBorder_inj (door_facts hu hl').1 o2.inTile hb
  exact (doors_inner md _ (hu T')).2.2.1 l hl l' hl' _ (opening_iff.2 o1) h

theorem ports_next (hG : Layout W H K s g) {T : Pos} (hT : T ∈ positions W H) {t : Side} (ht : t ∈ (K T).ports) :
    ∃ T' ∈ positions W H, Next T t T' := by
  rcases List.mem_append.1 ht with h | h
  · exact hG.ins T hT t h
  · obtain ⟨T', h1, h2, -⟩ := hG.outs T hT t h
    exact ⟨T', h1, h2⟩

/-- The outer border of the grid is closed. -/
theorem outer_wall (hG : Layout W H K s g) {T : Pos} (hT : T ∈ positions W H) {b : Border} (hb : b.InTile)
    (hi : ¬ b.Inner) (h : ∀ t, b = borderAt t.port t → ∀ T' ∈ positions W H, ¬ Next T t T') :
    shiftBorder T b ∈ (gridFloor md W H K s g).walls := by
  refine mem_walls.2 ⟨T, hT, b, Kind.mem_walls.2 ⟨hb, ?_, fun t ht e => ?_⟩, rfl⟩
  · by_contra hc; exact hi (not_closed_inner hG.used hc)
  · obtain ⟨T', h1, h2⟩ := ports_next hG hT ht
    exact h t e T' h1 h2

theorem gridFloor_valid (hG : Layout W H K s g) : (gridFloor md W H K s g).Valid := by
  refine ⟨⟨0, 0, 7 * W, 7 * H, ?_, ?_, fun x _ hx => ?_, fun y _ hy => ?_, fun b hb => ?_, fun d hd => ?_, fun c hc => ?_⟩,
    thresholds_nodup hG.used⟩
  · have := (mem_positions.1 hG.start_mem).1; omega
  · have := (mem_positions.1 hG.start_mem).2; omega
  · have hH := (mem_positions.1 hG.start_mem).2
    have h7 : x / 7 < W := by omega
    constructor
    · have h := outer_wall (md := md) hG (T := (x / 7, 0)) (mem_positions.2 ⟨h7, Nat.zero_lt_of_lt hH⟩)
        (b := ⟨false, x % 7, 0⟩) (by simp only [Border.InTile, Bool.false_eq_true, ite_false]; omega)
        (by simp only [Border.Inner, Bool.false_eq_true, ite_false]; omega) (by
          intro t e T' _ hn
          obtain rfl : t = D := by cases t <;> simp [borderAt, port] at e ⊢
          exact absurd hn.2 (Nat.succ_ne_zero _))
      have e : shiftBorder (x / 7, 0) ⟨false, x % 7, 0⟩ = ⟨false, x, 0⟩ :=
        congrArg₂ (Border.mk false) (Nat.div_add_mod x 7) rfl
      rwa [e] at h
    · have h := outer_wall (md := md) hG (T := (x / 7, H - 1)) (mem_positions.2 ⟨h7, Nat.sub_one_lt (by omega)⟩)
        (b := ⟨false, x % 7, 7⟩) (by simp only [Border.InTile, Bool.false_eq_true, ite_false]; omega)
        (by simp only [Border.Inner, Bool.false_eq_true, ite_false]; omega) (by
          intro t e T' hT' hn
          obtain rfl : t = U := by cases t <;> simp [borderAt, port] at e ⊢
          have h1 := (mem_positions.1 hT').2
          have h2 : T'.2 = H - 1 + 1 := hn.2
          omega)
      have e : shiftBorder (x / 7, H - 1) ⟨false, x % 7, 7⟩ = ⟨false, x, 7 * H⟩ :=
        congrArg₂ (Border.mk false) (Nat.div_add_mod x 7) (by show 7 * (H - 1) + 7 = 7 * H; omega)
      rwa [e] at h
  · have hW := (mem_positions.1 hG.start_mem).1
    have h7 : y / 7 < H := by omega
    constructor
    · have h := outer_wall (md := md) hG (T := (0, y / 7)) (mem_positions.2 ⟨Nat.zero_lt_of_lt hW, h7⟩)
        (b := ⟨true, 0, y % 7⟩) (by simp only [Border.InTile, ite_true]; omega)
        (by simp only [Border.Inner, ite_true]; omega) (by
          intro t e T' _ hn
          obtain rfl : t = L := by cases t <;> simp [borderAt, port] at e ⊢
          exact absurd hn.1 (Nat.succ_ne_zero _))
      have e : shiftBorder (0, y / 7) ⟨true, 0, y % 7⟩ = ⟨true, 0, y⟩ :=
        congrArg₂ (Border.mk true) rfl (Nat.div_add_mod y 7)
      rwa [e] at h
    · have h := outer_wall (md := md) hG (T := (W - 1, y / 7)) (mem_positions.2 ⟨Nat.sub_one_lt (by omega), h7⟩)
        (b := ⟨true, 7, y % 7⟩) (by simp only [Border.InTile, ite_true]; omega)
        (by simp only [Border.Inner, ite_true]; omega) (by
          intro t e T' hT' hn
          obtain rfl : t = R := by cases t <;> simp [borderAt, port] at e ⊢
          have h1 := (mem_positions.1 hT').1
          have h2 : T'.1 = W - 1 + 1 := hn.1
          omega)
      have e : shiftBorder (W - 1, y / 7) ⟨true, 7, y % 7⟩ = ⟨true, 7 * W, y⟩ :=
        congrArg₂ (Border.mk true) (by show 7 * (W - 1) + 7 = 7 * W; omega) (Nat.div_add_mod y 7)
      rwa [e] at h
  · obtain ⟨T, hT, ⟨v, x, y⟩, hl, rfl⟩ := mem_walls.1 hb
    have h1 := (Kind.mem_walls.1 hl).1
    have h2 := mem_positions.1 hT
    cases v <;> simp only [Border.InTile, Bool.false_eq_true, ite_false, ite_true, Border.InBox, shiftBorder] at h1 ⊢ <;>
      omega
  · obtain ⟨T, hT, l, hl, rfl⟩ := mem_doors.1 hd
    have h1 := (door_facts hG.used hl).1.inTile
    have h2 := mem_positions.1 hT
    obtain ⟨⟨v, x, y⟩, a, i⟩ := l
    cases v <;> simp only [Border.InTile, Bool.false_eq_true, ite_false, ite_true, Border.InBox, shiftBorder,
      shiftDoor] at h1 ⊢ <;> omega
  · have h1 := mem_positions.1 hG.start_mem
    have h2 := mem_positions.1 hG.goal_mem
    simp only [gridFloor, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp only [shiftCell] <;> omega

/-! ### Lifting runs -/

/-- A run in an unused tile is a run on the floor. -/
theorem lift_run (hu : ∀ T, K T ∈ usedKinds) {T : Pos} (hT : T ∈ positions W H) {O : List Door}
    (hO : ∀ d ∈ O, ∃ T' l, T' ≠ T ∧ l ∈ (K T').doors md ∧ d = shiftDoor T' l) {p : Cell} {x : Cell × List Door}
    (h : Relation.ReflTransGen (LStep ((K T).closed md) ((K T).doors md) (acts md)) (p, []) x) :
    (∀ l ∈ x.2, l ∈ (K T).doors md) ∧ Relation.ReflTransGen (LStep (· ∈ (gridFloor md W H K s g).walls)
      (gridFloor md W H K s g).doors (acts md)) (shiftCell T p, O) (shiftCell T x.1, x.2.map (shiftDoor T) ++ O) := by
  induction h with
  | refl => exact ⟨by simp, .refl⟩
  | @tail y z _ hs ih =>
    obtain ⟨i1, i2⟩ := ih
    have mem : ∀ l ∈ (K T).doors md, shiftDoor T l ∈ y.2.map (shiftDoor T) ++ O → l ∈ y.2 := by
      intro l hl hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨l', h1, h2⟩ := List.mem_map.1 hm
        rw [← (shiftDoor_inj hu (i1 l' h1) hl h2).2]; exact h1
      · obtain ⟨T', l', h1, h2, h3⟩ := hO _ hm
        exact absurd (shiftDoor_inj hu hl h2 h3).1.symm h1
    have occ : ∀ b : Border, b.Inner → ¬ Occ ((K T).doors md) y.2 b →
        ¬ Occ (gridFloor md W H K s g).doors (y.2.map (shiftDoor T) ++ O) (shiftBorder T b) := by
      rintro b hb hn ⟨d, hd, h⟩
      obtain ⟨T', hT', l, hl, rfl⟩ := mem_doors.1 hd
      rcases h with ⟨h1, e, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨e', b', o1, -, o2, o3, -⟩ := opens_shift hu hl h2
        obtain ⟨rfl, rfl⟩ := shiftBorder_inj hb o3.inTile o2
        exact hn ⟨l, hl, .inl ⟨mem l hl h1, e', o1⟩⟩
      · obtain ⟨rfl, h⟩ := shiftBorder_inj (door_facts hu hl).1 hb.inTile h2
        exact hn ⟨l, hl, .inr ⟨fun hm => h1 (List.mem_append_left _ (List.mem_map_of_mem hm)), h⟩⟩
    cases hs with
    | walk h1 h2 h3 =>
      have hi := not_closed_inner hu h2
      refine ⟨i1, i2.tail (.walk (h1.shift T) (fun hw => ?_) (occ _ hi h3))⟩
      obtain ⟨T', hT', l, hl, e⟩ := mem_walls.1 hw
      obtain ⟨rfl, rfl⟩ := shiftBorder_inj hi (Kind.mem_walls.1 hl).1 e
      exact h2 (Kind.mem_walls.1 hl).2.1
    | open_ h1 h2 h3 h4 h5 h6 =>
      refine ⟨?_, i2.tail (.open_ (mem_doors.2 ⟨T, hT, _, h1, rfl⟩) (fun hm => h2 (mem _ h1 hm)) (h3.shift T) (h4.shift T)
        (occ _ ?_ h5) ?_)⟩
      · rintro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        exacts [h1, i1 l hl]
      · obtain ⟨-, e', b', o1, o2, -⟩ := door_facts hu h1
        rw [(h4.unique o1).2]; exact o2
      · rcases h6 with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact .inl ⟨rfl, h⟩
        · exact .inr ⟨rfl, h⟩

/-- Tiles meet at their ports. -/
theorem port_shift {T T' : Pos} {t : Side} (h : Next T t T') :
    shiftBorder T' (borderAt t.opp.port t.opp) = shiftBorder T (borderAt t.port t) ∧
      Between (shiftBorder T (borderAt t.port t)) (shiftCell T t.port) (shiftCell T' t.opp.port) := by
  obtain ⟨X, Y⟩ := T
  obtain ⟨X', Y'⟩ := T'
  cases t <;> obtain ⟨h1, h2⟩ := h <;> simp only at h1 h2 <;> subst h1 <;> subst h2
  · refine ⟨congrArg₂ (Border.mk false) rfl (by show 7 * Y' + (6 + 1) = 7 * (Y' + 1) + 0; omega), .inr ?_⟩
    exact Separates.horizontal (7 * X' + 3) (7 * Y' + 6)
  · refine ⟨congrArg₂ (Border.mk false) rfl (by show 7 * (Y + 1) + 0 = 7 * Y + (6 + 1); omega), .inl ?_⟩
    exact Separates.horizontal (7 * X' + 3) (7 * Y + 6)
  · refine ⟨congrArg₂ (Border.mk true) (by show 7 * X' + (6 + 1) = 7 * (X' + 1) + 0; omega) rfl, .inr ?_⟩
    exact Separates.vertical (7 * X' + 6) (7 * Y' + 3)
  · refine ⟨congrArg₂ (Border.mk true) (by show 7 * (X + 1) + 0 = 7 * X + (6 + 1); omega) rfl, .inl ?_⟩
    exact Separates.vertical (7 * X + 6) (7 * Y' + 3)

/-- A port border belongs to two tiles only. -/
theorem port_border_cases {T T' T1 : Pos} {t : Side} (h : Next T t T') {b : Border} (hb : b.InTile)
    (e : shiftBorder T1 b = shiftBorder T (borderAt t.port t)) : (T1 = T ∧ b = borderAt t.port t) ∨
      (T1 = T' ∧ b = borderAt t.opp.port t.opp) := by
  obtain ⟨X, Y⟩ := T
  obtain ⟨X', Y'⟩ := T'
  obtain ⟨X1, Y1⟩ := T1
  obtain ⟨v, x, y⟩ := b
  cases t <;> cases v <;> simp only [Next, Border.InTile, shiftBorder, borderAt, port, opp, Border.mk.injEq, Prod.mk.injEq,
    Bool.false_eq_true, ite_false, ite_true, true_and, false_and, reduceCtorEq] at h hb e ⊢ <;> omega

/-- The step from a tile to the next one. -/
theorem lift_port (hG : Layout W H K s g) {T T' : Pos} {t : Side} (hn : Next T t T') (h1 : t ∈ (K T).outs)
    (h2 : t.opp ∈ (K T').ins) (O : List Door) : LStep (· ∈ (gridFloor md W H K s g).walls)
      (gridFloor md W H K s g).doors (acts md) (shiftCell T t.port, O) (shiftCell T' t.opp.port, O) := by
  have inner : ∀ {T1 : Pos} {b : Border}, b.Inner → shiftBorder T1 b ≠ shiftBorder T (borderAt t.port t) := by
    intro T1 b hb e
    rcases port_border_cases hn hb.inTile e with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact portBorder_not_inner _ hb
  refine .walk (port_shift hn).2 (fun hw => ?_) ?_
  · obtain ⟨T1, -, l, hl, e⟩ := mem_walls.1 hw
    obtain ⟨l1, -, l3⟩ := Kind.mem_walls.1 hl
    rcases port_border_cases hn l1 e.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact l3 _ (List.mem_append_right _ h1) rfl
    · exact l3 _ (List.mem_append_left _ h2) rfl
  · rintro ⟨d, hd, h⟩
    obtain ⟨T1, -, l, hl, rfl⟩ := mem_doors.1 hd
    rcases h with ⟨-, e, h⟩ | ⟨-, h⟩
    · obtain ⟨e', b', -, -, o2, o3, -⟩ := opens_shift hG.used hl h
      exact inner o3 o2.symm
    · exact inner (door_facts hG.used hl).1 h

/-- **Completeness.** A path of tiles, with times that increase along the path, gives a solution. -/
theorem solvable_of_path (hG : Layout W H K s g) (Vis : Set (Pos × Option Side)) (τ : Pos × Option Side → ℕ) (N : ℕ)
    (start : (s, none) ∈ Vis) (entr : ∀ x ∈ Vis, x.1 ∈ positions W H ∧ x.2 ∈ (K x.1).entries)
    (excl : ∀ T b b', (T, b) ∈ Vis → (T, b') ∈ Vis → b = b') (bound : ∀ x ∈ Vis, τ x ≤ N)
    (succ : ∀ x ∈ Vis, x.1 ≠ g → ∃ t ∈ (K x.1).exits x.2, ∃ T', Next x.1 t T' ∧ (T', some t.opp) ∈ Vis ∧
      τ x < τ (T', some t.opp)) : (gridFloor md W H K s g).Solvable (acts md) := by
  have hu := hG.used
  have key : ∀ n, ∀ x ∈ Vis, N - τ x = n → ∀ O : List Door,
      (∀ d ∈ O, ∃ y ∈ Vis, τ y < τ x ∧ ∃ l ∈ (K y.1).doors md, d = shiftDoor y.1 l) →
      ∃ O', Relation.ReflTransGen (LStep (· ∈ (gridFloor md W H K s g).walls) (gridFloor md W H K s g).doors (acts md))
        (shiftCell x.1 (entry x.2), O) (shiftCell g (3, 3), O') := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro ⟨T, a⟩ hx hn O hO
      obtain ⟨hT, ha⟩ := entr _ hx
      have hO' : ∀ d ∈ O, ∃ T' l, T' ≠ T ∧ l ∈ (K T').doors md ∧ d = shiftDoor T' l := by
        intro d hd
        obtain ⟨⟨T', b⟩, h1, h2, l, h3, h4⟩ := hO d hd
        refine ⟨T', l, ?_, h3, h4⟩
        rintro rfl
        rw [excl _ _ _ h1 hx] at h2
        exact lt_irrefl _ h2
      by_cases hg : T = g
      · subst hg
        have ha' : a = some U := by
          have : a ∈ (K T).entries := ha
          rw [hG.goal] at this
          simpa [Kind.entries, Kind.ins] using this
        subst ha'
        obtain ⟨⟨c, L⟩, h1, rfl⟩ := goal_reach md
        have h2 := reach_sound h1
        rw [← hG.goal] at h2
        exact ⟨_, (lift_run hu hT hO' h2).2⟩
      · obtain ⟨t, ht, T', h1, h2, h3⟩ := succ _ hx hg
        obtain ⟨⟨c, L⟩, h4, rfl⟩ := (first_visit md _ (hu T) a ha).2.2.2 t ht
        obtain ⟨h5, h6⟩ := lift_run (W := W) (H := H) (s := s) (g := g) hu hT hO' (reach_sound h4)
        obtain ⟨T'', -, h7, h8⟩ := hG.outs T hT t (exits_outs (hu T) ht)
        obtain rfl := h7.unique h1
        obtain ⟨O', h9⟩ := ih (N - τ (T'', some t.opp)) (by have := bound _ h2; omega) _ h2 rfl (L.map (shiftDoor T) ++ O) (by
          intro d hd
          rcases List.mem_append.1 hd with hd | hd
          · obtain ⟨l, h10, rfl⟩ := List.mem_map.1 hd
            exact ⟨_, hx, h3, l, h5 l h10, rfl⟩
          · obtain ⟨y, h10, h11, h12⟩ := hO d hd
            exact ⟨y, h10, h11.trans h3, h12⟩)
        exact ⟨O', (h6.tail (lift_port hG h1 (exits_outs (hu T) ht) h8 _)).trans h9⟩
  obtain ⟨O', h⟩ := key _ _ start rfl [] (by simp)
  exact solvable_of_lsteps (thresholds_nodup hu) h

/-- **The floor of a layout** is solvable if and only if there is a path of tiles; here: soundness. -/
theorem track_of_solvable (hG : Layout W H K s g) (h : (gridFloor md W H K s g).Solvable (acts md)) :
    ∃ Vis a, Track W H K s Vis g a := by
  obtain ⟨V, O, r⟩ := exists_simpleRun (thresholds_nodup hG.used) (swings_free hG.used) h
  exact exists_track hG r

/-! ### Legality -/

/-- The opening cells of the push version. -/
def openCells : List Cell := [(3, 1), (1, 3), (3, 5), (5, 3)]

theorem opening_push : ∀ k ∈ usedKinds, ∀ d ∈ k.doors .push, ∃ o ∈ opening d, o.1 ∈ openCells := by decide +kernel

theorem opening_push_inj : ∀ k ∈ usedKinds, ∀ d ∈ k.doors .push, ∀ d' ∈ k.doors .push, ∀ o ∈ opening d, ∀ o' ∈ opening d',
    o.1 = o'.1 → d = d' := by decide +kernel

/-- Different doors of the push version open into cells that do not touch. -/
theorem opening_far (hu : ∀ T, K T ∈ usedKinds) {d d' : Door} (hd : d ∈ (gridFloor .push W H K s g).doors)
    (hd' : d' ∈ (gridFloor .push W H K s g).doors) (hne : d ≠ d') : ∃ e b e' b', OpensInto d e b ∧ OpensInto d' e' b' ∧
      (e.1 + 1 < e'.1 ∨ e'.1 + 1 < e.1 ∨ e.2 + 1 < e'.2 ∨ e'.2 + 1 < e.2) := by
  obtain ⟨T, -, l, hl, rfl⟩ := mem_doors.1 hd
  obtain ⟨T', -, l', hl', rfl⟩ := mem_doors.1 hd'
  obtain ⟨⟨p, b⟩, o1, o2⟩ := opening_push _ (hu T) l hl
  obtain ⟨⟨p', b'⟩, o1', o2'⟩ := opening_push _ (hu T') l' hl'
  refine ⟨_, _, _, _, (opening_iff.1 o1).shift T, (opening_iff.1 o1').shift T', ?_⟩
  have h : T ≠ T' ∨ p ≠ p' := by
    by_contra hc
    push Not at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact hne (by rw [opening_push_inj _ (hu T) l hl l' hl' _ o1 _ o1' rfl])
  obtain ⟨X, Y⟩ := T
  obtain ⟨X', Y'⟩ := T'
  simp only [openCells, List.mem_cons, List.not_mem_nil, or_false] at o2 o2'
  simp only [shiftCell]
  rcases o2 with rfl | rfl | rfl | rfl <;> rcases o2' with rfl | rfl | rfl | rfl <;>
    simp only [ne_eq, Prod.mk.injEq, not_true_eq_false, or_false, and_self] at h ⊢ <;> omega

end Doors.Motion
