import Doors.Open.Problems
import Doors.Motion.NP

/-!
# Pull-Open-Doors with a legal placement is reachability in a directed graph

If no two doors ever need the same border, an agent who only pulls can go from a cell to a neighbouring
cell iff no wall is between them and a door between them opens into the first cell. Pulling a door blocks
only a border of the cell that the agent is about to leave, and there is never a reason to come back.
-/

namespace Doors.Motion

/-- The agent can go from `c` to `c'` directly: there is no wall between them, and a door between them
opens into `c`. -/
def Arc (F : Floor) (c c' : Cell) : Prop :=
  ∃ b, Between b c c' ∧ b ∉ F.walls ∧ ∀ d ∈ F.doors, d.border = b → ∃ b', OpensInto d c b'

/-- A door opens into one of the two cells at its threshold. -/
theorem opens_side {d : Door} {e c c' : Cell} {b : Border} (h : OpensInto d e b) (hb : Between d.border c c') :
    e = c ∨ e = c' := by
  cases h <;> rcases hb with hb | hb <;> cases hb <;> simp

/-- An open door stands at the border of the cell that it opens into. -/
theorem swing_side {d : Door} {e c c' : Cell} {b : Border} (h : OpensInto d e b) (hb : Between b c c') :
    e = c ∨ e = c' := by
  cases h with
  | right x y h => cases h <;> rcases hb with hb | hb <;> cases hb <;> simp
  | left x y h => cases h <;> rcases hb with hb | hb <;> cases hb <;> simp
  | up x y h => cases h <;> rcases hb with hb | hb <;> cases hb <;> simp
  | down x y h => cases h <;> rcases hb with hb | hb <;> cases hb <;> simp

/-- An open door leaves its threshold. -/
theorem swing_ne {d : Door} {e : Cell} {b : Border} (h : OpensInto d e b) : d.border ≠ b := by
  cases h <;> simp

section

variable {F : Floor}

/-- Whatever the placement is, an agent who only pulls stays in cells that can be reached by arcs. -/
theorem arcs_of_lsteps {x : Cell × List Door}
    (h : Relation.ReflTransGen (LStep (· ∈ F.walls) F.doors {.pull}) (F.start, []) x) :
    Relation.ReflTransGen (Arc F) F.start x.1 ∧
      ∀ d ∈ x.2, ∀ e b, OpensInto d e b → Relation.ReflTransGen (Arc F) F.start e := by
  induction h with
  | refl => exact ⟨.refl, by simp⟩
  | tail _ hs ih =>
    obtain ⟨h1, h2⟩ := ih
    cases hs with
    | @walk c c' O b hb hw ho =>
      refine ⟨?_, h2⟩
      -- the doors on this border are open
      have hopen : ∀ d ∈ F.doors, d.border = b → d ∈ O := by
        intro d hd e
        by_contra hn
        exact ho ⟨d, hd, .inr ⟨hn, e⟩⟩
      by_cases hex : ∃ d ∈ F.doors, d.border = b ∧ ∃ b', OpensInto d c' b'
      · obtain ⟨d, hd, e, b', hop⟩ := hex
        exact h2 d (hopen d hd e) _ _ hop
      · by_cases hall : ∀ d ∈ F.doors, d.border = b → ∃ b', OpensInto d c b'
        · exact h1.tail ⟨b, hb, hw, hall⟩
        · exfalso
          push Not at hall
          obtain ⟨d, hd, e, hno⟩ := hall
          -- such a door has no opening cell at all, so it lies at the edge of the quadrant
          subst e
          obtain ⟨⟨v, X, Y⟩, s, i⟩ := d
          have hc' : ∀ b', ¬ OpensInto ⟨⟨v, X, Y⟩, s, i⟩ c' b' := fun b' ho => hex ⟨_, hd, rfl, b', ho⟩
          rcases hb with hb | hb <;> cases hb <;> cases s
          · exact hno _ (.left _ _ i)
          · exact hc' _ (.right _ _ i)
          · exact hno _ (.down _ _ i)
          · exact hc' _ (.up _ _ i)
          · exact hc' _ (.left _ _ i)
          · exact hno _ (.right _ _ i)
          · exact hc' _ (.down _ _ i)
          · exact hno _ (.up _ _ i)
    | @open_ c c' e O d b hd hn hb hop ho hm =>
      refine ⟨h1, fun d' hd' e' b' ho' => ?_⟩
      rcases List.mem_cons.1 hd' with rfl | hd'
      · obtain ⟨rfl, -⟩ := ho'.unique hop
        rcases hm with ⟨-, hm⟩ | ⟨rfl, -⟩
        · simp at hm
        · exact h1
      · exact h2 d' hd' _ _ ho'

/-- **The converse**: along a path that visits no cell twice, every door can be pulled when it is needed. -/
theorem lsteps_of_chain (hN : (F.doors.map Door.border).Nodup) (hA : F.Apart) : ∀ (l : List Cell) (c : Cell) (V : List Cell)
    (O : List Door), List.IsChain (Arc F) (c :: l) → (c :: l).Nodup → (∀ v ∈ V, v ∉ c :: l) →
      (∀ d ∈ O, d ∈ F.doors ∧ ∀ e b, OpensInto d e b → e ∈ V) → ∀ t ∈ c :: l,
        ∃ O', Relation.ReflTransGen (LStep (· ∈ F.walls) F.doors {.pull}) (c, O) (t, O')
  | [], c, V, O, _, _, _, _, t, ht => by
    obtain rfl := List.mem_singleton.1 ht
    exact ⟨O, .refl⟩
  | c' :: l, c, V, O, hch, hnd, hV, hO, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨O, .refl⟩
    obtain ⟨⟨b, hb, hw, harc⟩, hch'⟩ := List.isChain_cons_cons.1 hch
    have hnd' := (List.nodup_cons.1 hnd).2
    have hcl := (List.nodup_cons.1 hnd).1
    have cV : c ∉ V := fun h => hV c h List.mem_cons_self
    have c'V : c' ∉ V := fun h => hV c' h (List.mem_cons_of_mem _ List.mem_cons_self)
    -- an open door does not stand on the border between `c` and `c'`
    have hold : ∀ d ∈ O, ∀ e, ¬ OpensInto d e b := by
      intro d hd e hop
      have he := (hO d hd).2 _ _ hop
      rcases swing_side hop hb with rfl | rfl
      · exact cV he
      · exact c'V he
    have hV' : ∀ v ∈ c :: V, v ∉ c' :: l := by
      intro v hv hv'
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hcl hv'
      · exact hV v hv (List.mem_cons_of_mem _ hv')
    by_cases hd : ∃ d ∈ F.doors, d.border = b
    · obtain ⟨d, hd, rfl⟩ := hd
      obtain ⟨b', hop⟩ := harc d hd rfl
      have hdO : d ∉ O := fun h => cV ((hO d h).2 _ _ hop)
      have s1 : LStep (· ∈ F.walls) F.doors {.pull} (c, O) (c, d :: O) := by
        refine .open_ hd hdO hb hop ?_ (.inr ⟨rfl, rfl⟩)
        rintro ⟨d2, h2, ⟨h3, e2, h4⟩ | ⟨h3, h4⟩⟩
        · have hne : d ≠ d2 := by rintro rfl; exact hdO h3
          exact (hA d hd d2 h2 hne _ _ hop).2 _ h4
        · by_cases hne : d = d2
          · subst hne; exact swing_ne hop h4
          · exact (hA d hd d2 h2 hne _ _ hop).1 h4
      have s2 : LStep (· ∈ F.walls) F.doors {.pull} (c, d :: O) (c', d :: O) := by
        refine .walk hb hw ?_
        rintro ⟨d2, h2, ⟨h3, e2, h4⟩ | ⟨h3, h4⟩⟩
        · rcases List.mem_cons.1 h3 with rfl | h3
          · exact swing_ne h4 rfl
          · exact hold d2 h3 _ h4
        · exact h3 (by rw [List.inj_on_of_nodup_map hN h2 hd h4]; exact List.mem_cons_self)
      obtain ⟨O', h⟩ := lsteps_of_chain hN hA l c' (c :: V) (d :: O) hch' hnd' hV' (by
        intro d2 h2
        rcases List.mem_cons.1 h2 with rfl | h2
        · exact ⟨hd, fun e b2 h3 => by rw [(h3.unique hop).1]; exact List.mem_cons_self⟩
        · exact ⟨(hO d2 h2).1, fun e b2 h3 => List.mem_cons_of_mem _ ((hO d2 h2).2 _ _ h3)⟩) t ht
      exact ⟨O', .head s1 (.head s2 h)⟩
    · have s : LStep (· ∈ F.walls) F.doors {.pull} (c, O) (c', O) := by
        refine .walk hb hw ?_
        rintro ⟨d2, h2, ⟨h3, e2, h4⟩ | ⟨h3, h4⟩⟩
        · exact hold d2 h3 _ h4
        · exact hd ⟨d2, h2, h4⟩
      obtain ⟨O', h⟩ := lsteps_of_chain hN hA l c' (c :: V) O hch' hnd' hV'
        (fun d2 h2 => ⟨(hO d2 h2).1, fun e b2 h3 => List.mem_cons_of_mem _ ((hO d2 h2).2 _ _ h3)⟩) t ht
      exact ⟨O', .head s h⟩

/-- **Pulling with a legal placement is reachability.** -/
theorem solvable_pull_iff (hN : (F.doors.map Door.border).Nodup) (hA : F.Apart) :
    F.Solvable {.pull} ↔ Relation.ReflTransGen (Arc F) F.start F.target := by
  constructor
  · intro h
    obtain ⟨O, h⟩ := lsteps_of_solvable hN h
    exact (arcs_of_lsteps h).1
  · intro h
    obtain ⟨l, h1, h2, h3⟩ := exists_nodup_chain h
    obtain ⟨O, h⟩ := lsteps_of_chain hN hA l F.start [] [] h1 h2 (by simp) (by simp) _ h3
    exact solvable_of_lsteps hN h

end

/-! ### Legal placements -/

/-- The two ends of a border. -/
def ends (b : Border) : Plane × Plane :=
  (toPlane (b.x, b.y), if b.vertical then toPlane (b.x, b.y + 1) else toPlane (b.x + 1, b.y))

/-- The area of a door contains its threshold and the border it swings onto, for every shape. -/
theorem corners_mem (S : Shape) {d : Door} {e : Cell} {b : Border} (h : OpensInto d e b) :
    ((ends d.border).1 ∈ doorRegion S d.toThreshold d.toOrientation ∧
      (ends d.border).2 ∈ doorRegion S d.toThreshold d.toOrientation) ∧
    (ends b).1 ∈ doorRegion S d.toThreshold d.toOrientation ∧ (ends b).2 ∈ doorRegion S d.toThreshold d.toOrientation := by
  have p0 : ((0, 0) : Plane) ∈ S.base := by cases S <;> simp [Shape.base]
  have p1 : ((1, 0) : Plane) ∈ S.base := by cases S <;> simp [Shape.base]
  have p2 : ((0, 1) : Plane) ∈ S.base := by cases S <;> simp [Shape.base]
  have q0 := Set.mem_image_of_mem (fun q : Plane => d.toThreshold.hingePoint d.toOrientation +
    q.1 • d.toThreshold.along d.toOrientation + q.2 • d.toThreshold.across d.toOrientation) p0
  have q1 := Set.mem_image_of_mem (fun q : Plane => d.toThreshold.hingePoint d.toOrientation +
    q.1 • d.toThreshold.along d.toOrientation + q.2 • d.toThreshold.across d.toOrientation) p1
  have q2 := Set.mem_image_of_mem (fun q : Plane => d.toThreshold.hingePoint d.toOrientation +
    q.1 • d.toThreshold.along d.toOrientation + q.2 • d.toThreshold.across d.toOrientation) p2
  change _ ∈ doorRegion S _ _ at q0 q1 q2
  cases h with
  | right x y h => cases h <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, Threshold.along,
      Threshold.across, toPlane, ends] at q0 q1 q2 ⊢ <;> simp_all
  | left x y h => cases h <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, Threshold.along,
      Threshold.across, toPlane, ends] at q0 q1 q2 ⊢ <;> simp_all
  | up x y h => cases h <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, Threshold.along,
      Threshold.across, toPlane, ends] at q0 q1 q2 ⊢ <;> simp_all
  | down x y h => cases h <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, Threshold.along,
      Threshold.across, toPlane, ends] at q0 q1 q2 ⊢ <;> simp_all

/-- The area of a door contains its threshold, even if the door has no cell to open into. -/
theorem threshold_mem (S : Shape) (d : Door) : (ends d.border).1 ∈ doorRegion S d.toThreshold d.toOrientation := by
  have p0 : ((0, 0) : Plane) ∈ S.base := by cases S <;> simp [Shape.base]
  have p1 : ((1, 0) : Plane) ∈ S.base := by cases S <;> simp [Shape.base]
  obtain ⟨⟨v, x, y⟩, s, i⟩ := d
  cases i
  · refine ⟨_, p0, ?_⟩
    cases v <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, toPlane, ends]
  · refine ⟨_, p1, ?_⟩
    cases v <;> simp [Door.toThreshold, Door.toOrientation, Threshold.hingePoint, Threshold.along, toPlane, ends]

/-- **Legal placements keep the doors apart**, for every door shape. -/
theorem Floor.Legal.apart {S : Shape} {F : Floor} (h : F.Legal S) : F.Apart := by
  intro d hd d' hd' hne e b hop
  obtain ⟨i, rfl⟩ := List.get_of_mem hd
  obtain ⟨j, rfl⟩ := List.get_of_mem hd'
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  constructor
  · intro hb
    exact h hij ⟨_, (corners_mem S hop).2.1, by rw [← hb]; exact threshold_mem S _⟩
  · intro e' hop'
    exact h hij ⟨_, (corners_mem S hop).2.1, (corners_mem S hop').2.1⟩

end Doors.Motion
