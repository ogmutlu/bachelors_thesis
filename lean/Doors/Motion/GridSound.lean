import Doors.Motion.Grid

/-!
# From a run on the floor to a path of tiles
-/

namespace Doors.Motion

open Side

variable {md : Mode} {W H : ℕ} {K : Pos → Kind} {s g : Pos}

/-- The visited tiles with their entrances form a path that visits each tile once and has reached
the tile `T` with the entrance `a`. -/
structure Track (W H : ℕ) (K : Pos → Kind) (s : Pos) (Vis : Set (Pos × Option Side)) (T : Pos) (a : Option Side) :
    Prop where
  /-- The start is visited. -/
  start : (s, none) ∈ Vis
  /-- The current tile is visited. -/
  cur : (T, a) ∈ Vis
  /-- Tiles are entered through entrances. -/
  entr : ∀ x ∈ Vis, x.1 ∈ positions W H ∧ x.2 ∈ (K x.1).entries
  /-- Each tile is visited once. -/
  excl : ∀ T' b b', (T', b) ∈ Vis → (T', b') ∈ Vis → b = b'
  /-- All tiles but the current one are left again. -/
  succ : ∀ x ∈ Vis, x ≠ (T, a) → ∃ t ∈ (K x.1).exits x.2, ∃ T', Next x.1 t T' ∧ (T', some t.opp) ∈ Vis

/-- The cells next to the entrances of the visited tiles are visited. -/
def Back (V : List Cell) (Vis : Set (Pos × Option Side)) : Prop :=
  ∀ T b, (T, some b) ∈ Vis → shiftCell T b.port ∈ V ∧ ∃ T', Next T b T' ∧ shiftCell T' b.opp.port ∈ V

/-- A tile has been left through the exit `t`. -/
def Left (md : Mode) (K : Pos → Kind) (V : List Cell) (ω : Pos → List Door) (T : Pos) (a : Option Side) (t : Side) :
    Prop :=
  t ∈ (K T).exits a ∧ (t.port, ω T) ∈ reach md (K T) (entry a, []) ∧
    ∃ T', Next T t T' ∧ shiftCell T' t.opp.port ∈ V

/-- The agent visits its tile for the first time. -/
structure First (md : Mode) (K : Pos → Kind) (V : List Cell) (O : List Door) (c : Cell) (Vis : Set (Pos × Option Side))
    (T : Pos) (a : Option Side) (ω : Pos → List Door) : Prop where
  link : Link md K O ω
  back : Back V Vis
  fresh : ∀ T', (∀ b, (T', b) ∉ Vis) → ω T' = []
  left : ∀ x ∈ Vis, x ≠ (T, a) → ∃ t, Left md K V ω x.1 x.2 t
  here : ∃ p, InCell p ∧ c = shiftCell T p ∧ (p, ω T) ∈ reach md (K T) (entry a, [])

/-- The agent is in a tile for the second time. -/
def Second (md : Mode) (K : Pos → Kind) (V : List Cell) (O : List Door) (c : Cell) (Vis : Set (Pos × Option Side)) :
    Prop :=
  ∃ T a t b O', ∃ ω, Link md K O ω ∧ (T, a) ∈ Vis ∧ b ∈ (K T).ins ∧ some b ≠ a ∧
    SecondOk md (K T) a t b O' (reach md (K T) (b.port, O')) ∧
    (∀ x, some x = a ∨ x = t ∨ x = b → ∃ T', Next T x T' ∧ shiftCell T' x.opp.port ∈ V) ∧
    ∃ p, InCell p ∧ c = shiftCell T p ∧ (p, ω T) ∈ reach md (K T) (b.port, O')

theorem closedTest_step {k : Kind} {l : List (Cell × List Door)} (h : closedTest md k l = true) {x y : Cell × List Door}
    (hx : x ∈ l) (hs : LStep (k.closed md) (k.doors md) (acts md) x y) : y ∈ l := by
  simp only [closedTest, List.all_eq_true, decide_eq_true_eq] at h
  exact h x hx y (mem_nextStates.2 hs)

theorem exits_outs {k : Kind} (hk : k ∈ usedKinds) {a : Option Side} {t : Side} (h : t ∈ k.exits a) : t ∈ k.outs := by
  cases k <;> try exact h
  rename_i r
  simp only [Kind.exits] at h
  split at h
  · simp only [List.mem_singleton] at h; simp [Kind.outs, h]
  · simp only [List.mem_singleton] at h; simp [Kind.outs, h]

theorem ins_entries {k : Kind} {t : Side} (h : t ∈ k.ins) : some t ∈ k.entries := by
  cases k <;> first | exact List.mem_map_of_mem h | simp [Kind.ins] at h

theorem LStep.mono {V V' : List Cell} (h : V ⊆ V') {Vis : Set (Pos × Option Side)} (hb : Back V Vis) : Back V' Vis :=
  fun T b hb' => ⟨h (hb T b hb').1, (hb T b hb').2.imp fun _ h1 => ⟨h1.1, h h1.2⟩⟩

theorem Left.mono {V V' : List Cell} (h : V ⊆ V') {ω : Pos → List Door} {T : Pos} {a : Option Side} {t : Side}
    (hl : Left md K V ω T a t) : Left md K V' ω T a t :=
  ⟨hl.1, hl.2.1, hl.2.2.imp fun _ h1 => ⟨h1.1, h h1.2⟩⟩

/-- **The path of tiles follows the agent.** -/
theorem track_of_simpleRun (hG : Layout W H K s g) {V : List Cell} {c : Cell} {O : List Door}
    (r : SimpleRun (· ∈ (gridFloor md W H K s g).walls) (gridFloor md W H K s g).doors (acts md)
      (shiftCell s (3, 3)) V c O) :
    ∃ Vis T a, Track W H K s Vis T a ∧ ((∃ ω, First md K V O c Vis T a ω) ∨ Second md K V O c Vis) := by
  have hu := hG.used
  have he : (none : Option Side) ∈ (K s).entries := by rw [hG.start]; simp [Kind.entries]
  -- one step, without changes of the visited cells
  have step : ∀ {V V' : List Cell} {c c' : Cell} {O O' : List Door} {Vis : Set (Pos × Option Side)} {T : Pos}
      {a : Option Side}, V ⊆ V' → c ∈ V → (c' = c ∨ (c' ∉ V ∧ c' ∈ V')) → Track W H K s Vis T a →
      ((∃ ω, First md K V O c Vis T a ω) ∨ Second md K V O c Vis) →
      LStep (· ∈ (gridFloor md W H K s g).walls) (gridFloor md W H K s g).doors (acts md) (c, O) (c', O') →
      ∃ Vis' T' a', Track W H K s Vis' T' a' ∧ ((∃ ω, First md K V' O' c' Vis' T' a' ω) ∨ Second md K V' O' c' Vis') := by
    intro V V' c c' O O' Vis T a hVV hcV hc' hT hI hs
    rcases hI with ⟨ω, hF⟩ | ⟨T2, a2, t2, b2, O2, ω, hL, hv, hb, hne, hok, hout, p, hp, rfl, hr⟩
    · obtain ⟨p, hp, rfl, hr⟩ := hF.here
      obtain ⟨hTm, hTe⟩ := hT.entr _ hT.cur
      obtain ⟨f1, f2, f3, f4⟩ := first_visit md _ (hu T) a hTe
      rcases local_or_exit hu hF.link hTm hp hs with ⟨p', L, rfl, hp', hl, hL'⟩ | ⟨rfl, t, T', ht, rfl, hn, rfl⟩
      · refine ⟨Vis, T, a, hT, .inl ⟨_, hL', LStep.mono hVV hF.back, ?_, ?_, p', hp', rfl, ?_⟩⟩
        · intro T1 h1
          have : T1 ≠ T := by rintro rfl; exact h1 a hT.cur
          rw [Function.update_of_ne this]; exact hF.fresh T1 h1
        · intro x hx hxT
          obtain ⟨t, h1⟩ := hF.left x hx hxT
          have : x.1 ≠ T := by
            rintro rfl
            exact hxT (Prod.ext rfl (hT.excl _ _ _ hx hT.cur))
          refine ⟨t, ?_⟩
          have := h1.mono hVV
          unfold Left at this ⊢
          rwa [Function.update_of_ne ‹x.1 ≠ T›]
        · rw [Function.update_self]; exact closedTest_step f1 hr hl
      · have hcn : shiftCell T' t.opp.port ∉ V := by
          rcases hc' with h | h
          · exact absurd (shiftCell_inj (port_inCell _) (port_inCell _) h).1 hn.ne
          · exact h.1
        rcases f3 _ hr t (mem_all t) rfl with e | e
        · subst e
          obtain ⟨T'', h1, h2⟩ := (hF.back T t hT.cur).2
          rw [h1.unique hn] at h2
          exact absurd h2 hcn
        · obtain ⟨T'', hT'm, hn', hin⟩ := hG.outs T hTm t (exits_outs (hu T) e)
          obtain rfl := hn'.unique hn
          have hc2 : shiftCell T'' t.opp.port ∈ V' := by
            rcases hc' with h | h
            · exact absurd (shiftCell_inj (port_inCell _) (port_inCell _) h).1 hn.ne
            · exact h.2
          by_cases hv : ∃ b, (T'', b) ∈ Vis
          · obtain ⟨b, hb⟩ := hv
            have hbT : ((T'', b) : Pos × Option Side) ≠ (T, a) := fun h => hn.ne (congrArg Prod.fst h)
            obtain ⟨x, h1, h2, T3, h3, h4⟩ := hF.left _ hb hbT
            have hne : some t.opp ≠ b := by
              rintro rfl; exact hcn (hF.back T'' _ hb).1
            have ok := second_visit md _ (hu T'') b (hT.entr _ hb).2 _ h2 x h1 rfl t.opp hin hne
            refine ⟨Vis, T, a, hT, .inr ⟨T'', b, x, t.opp, ω T'', ω, hF.link, hb, hin, hne, ok, ?_, _, port_inCell _, rfl,
              ok.2.1⟩⟩
            rintro y (rfl | rfl | rfl)
            · obtain ⟨T4, h5, h6⟩ := (hF.back T'' _ hb).2
              exact ⟨T4, h5, hVV h6⟩
            · exact ⟨T3, h3, hVV h4⟩
            · refine ⟨T, hn.symm, hVV ?_⟩
              have : t.opp.opp = t := by cases t <;> rfl
              rw [this]; exact hcV
          · push Not at hv
            have hω : ω T'' = [] := hF.fresh T'' hv
            have hopp : t.opp.opp = t := by cases t <;> rfl
            have ent : some t.opp ∈ (K T'').entries := ins_entries hin
            refine ⟨insert (T'', some t.opp) Vis, T'', some t.opp, ⟨.inr hT.start, .inl rfl, ?_, ?_, ?_⟩,
              .inl ⟨ω, hF.link, ?_, ?_, ?_, _, port_inCell _, rfl, ?_⟩⟩
            · rintro x (rfl | hx)
              · exact ⟨hT'm, ent⟩
              · exact hT.entr x hx
            · rintro T1 b b' (h1 | h1) (h2 | h2)
              · rw [Prod.mk.injEq] at h1 h2; rw [h1.2, h2.2]
              · rw [Prod.mk.injEq] at h1; rw [h1.1] at h2; exact absurd h2 (hv _)
              · rw [Prod.mk.injEq] at h2; rw [h2.1] at h1; exact absurd h1 (hv _)
              · exact hT.excl T1 b b' h1 h2
            · rintro x (rfl | hx) hxn
              · exact absurd rfl hxn
              · by_cases hxT : x = (T, a)
                · subst hxT
                  exact ⟨t, e, T'', hn, .inl rfl⟩
                · obtain ⟨y, h1, T1, h2, h3⟩ := hT.succ x hx hxT
                  exact ⟨y, h1, T1, h2, .inr h3⟩
            · rintro T1 b (h1 | h1)
              · rw [Prod.mk.injEq, Option.some.injEq] at h1
                obtain ⟨rfl, rfl⟩ := h1
                exact ⟨hc2, T, hn.symm, by rw [hopp]; exact hVV hcV⟩
              · exact LStep.mono hVV hF.back T1 b h1
            · intro T1 h1
              exact hF.fresh T1 fun b hb => h1 b (.inr hb)
            · rintro x (rfl | hx) hxn
              · exact absurd rfl hxn
              · by_cases hxT : x = (T, a)
                · subst hxT
                  exact ⟨t, e, hr, T'', hn, hc2⟩
                · obtain ⟨y, h1⟩ := hF.left x hx hxT
                  exact ⟨y, h1.mono hVV⟩
            · rw [hω]
              exact (first_visit md _ (hu T'') _ ent).2.1
    · obtain ⟨hTm, hTe⟩ := hT.entr _ hv
      rcases local_or_exit hu hL hTm hp hs with ⟨p', L, rfl, hp', hl, hL'⟩ | ⟨rfl, t, T', ht, rfl, hn, rfl⟩
      · refine ⟨Vis, T, a, hT, .inr ⟨T2, a2, t2, b2, O2, _, hL', hv, hb, hne, hok, fun x hx => ?_, p', hp', rfl, ?_⟩⟩
        · obtain ⟨T', h1, h2⟩ := hout x hx
          exact ⟨T', h1, hVV h2⟩
        · rw [Function.update_self]; exact closedTest_step hok.1 hr hl
      · obtain ⟨T1, h1, h2⟩ := hout t (hok.2.2 _ hr t (mem_all t) rfl)
        rw [h1.unique hn] at h2
        rcases hc' with h | h
        · exact absurd (shiftCell_inj (port_inCell _) (port_inCell _) h).1 hn.ne
        · exact absurd h2 h.1
  induction r with
  | init =>
    refine ⟨{(s, none)}, s, none, ⟨rfl, rfl, ?_, ?_, ?_⟩, .inl ⟨fun _ => [], ⟨by simp, by simp⟩, ?_, fun _ _ => rfl, ?_,
      (3, 3), ⟨by simp, by simp⟩, rfl, ?_⟩⟩
    · rintro x rfl; exact ⟨hG.start_mem, he⟩
    · rintro T b b' h1 h2
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2; rw [h1.2, h2.2]
    · rintro x rfl h; exact absurd rfl h
    · rintro T b h; simp at h
    · rintro x rfl h; exact absurd rfl h
    · exact (first_visit md _ (hu s) none he).2.1
  | @walk V c c' O b r h1 h2 h3 h4 ih =>
    obtain ⟨Vis, T, a, hT, hI⟩ := ih
    exact step (List.subset_cons_self _ _) r.mem (.inr ⟨h4, List.mem_cons_self ..⟩) hT hI (.walk h1 h2 h3)
  | open_ r h1 h2 h3 h4 h5 h6 ih =>
    obtain ⟨Vis, T, a, hT, hI⟩ := ih
    exact step (List.Subset.refl _) r.mem (.inl rfl) hT hI (.open_ h1 h2 h3 h4 h5 h6)

/-- **Soundness.** A solution of the floor gives a path of tiles. -/
theorem exists_track (hG : Layout W H K s g) {V : List Cell} {O : List Door}
    (r : SimpleRun (· ∈ (gridFloor md W H K s g).walls) (gridFloor md W H K s g).doors (acts md)
      (shiftCell s (3, 3)) V (shiftCell g (3, 3)) O) : ∃ Vis a, Track W H K s Vis g a := by
  obtain ⟨Vis, T, a, hT, ⟨ω, hF⟩ | ⟨T2, a2, t2, b2, O2, ω, hL, hv, hb, hne, hok, hout, p, hp, e, hr⟩⟩ :=
    track_of_simpleRun hG r
  · obtain ⟨p, hp, e, -⟩ := hF.here
    obtain ⟨rfl, -⟩ := shiftCell_inj (by simp [InCell]) hp e
    exact ⟨Vis, a, hT⟩
  · obtain ⟨rfl, -⟩ := shiftCell_inj (by simp [InCell]) hp e
    have h1 := (hT.entr _ hv).2
    simp only at h1
    rw [hG.goal] at h1 hb
    simp only [Kind.entries, Kind.ins, List.map_cons, List.map_nil, List.mem_singleton] at h1 hb
    exact absurd (by rw [h1, hb]) hne

end Doors.Motion
