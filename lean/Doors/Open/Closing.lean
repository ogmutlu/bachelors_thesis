import Doors.Open.PullLegal

/-!
# When closing doors does not help

This proves the conjecture of the thesis about Push-Open/Close-Doors, for the closing rule of
`Doors.Open.Problems`: closing never helps an agent who only pushes. It also does not help an agent who only
pulls if no two doors ever need the same border, for example if the placement is legal.

Closing a door frees the border on which it stood. An agent who only pushes can close it only from the other
side of this border, so both sides have been reached already. An agent who only pulls was in the opening range
when the door was opened, and could have crossed the border just before that. But if the border is a wall, then
closing the door can make place for a door on the other side of this wall. So the second result needs its
assumption.
-/

namespace Doors.Motion

section

variable (F : Floor) (A : Set Action)

/-- A run that visits no cell twice and walks through every door right after opening it. The list `V`
contains the visited cells, and `O` the open doors. -/
inductive Route : List Cell → Cell → List Door → Prop
  | init : Route [F.start] F.start []
  | walk {V : List Cell} {c c' : Cell} {O : List Door} {b : Border} : Route V c O → Between b c c' → b ∉ F.walls →
      ¬ Occ F.doors O b → c' ∉ V → Route (c' :: V) c' O
  | door {V : List Cell} {c c' e : Cell} {O : List Door} {d : Door} {b : Border} : Route V c O → d ∈ F.doors → d ∉ O →
      Between d.border c c' → OpensInto d e b → May A c c' e → ¬ Occ F.doors O b → d.border ∉ F.walls →
        ¬ Occ F.doors (d :: O) d.border → c' ∉ V → Route (c' :: V) c' (d :: O)

/-- Both sides of a border are in `S`, or the border is a wall. -/
def Both (S : Set Cell) (b : Border) : Prop := b ∈ F.walls ∨ ∀ a a', Between b a a' → a ∈ S ∧ a' ∈ S

/-- What is known about the border on which a door stood that has been closed again. -/
def Freed (S : Set Cell) (b : Border) : Prop :=
  Both F S b ∧ (.push ∈ A → ∃ a a', Between b a a' ∧ a ∈ S ∧ a' ∈ S)

/-- Each door of a route is open, or it has been closed again. -/
def Uses (S : Set Cell) (z : Fin F.doors.length → Bool) (O : List Door) : Prop :=
  ∀ d ∈ O, ∃ i, F.doors.get i = d ∧ (z i = true ∨ ∀ e b, OpensInto d e b → Freed F A S b)

/-- What is known about the states of the doors: a set `S` of cells with routes that contains the sides of the
thresholds of all open doors; if the agent can pull, it also contains the sides of the borders on which the
doors stand; and no two doors are at the same place. -/
structure Known (S : Set Cell) (z : Fin F.doors.length → Bool) : Prop where
  route : ∀ v ∈ S, ∃ V O, Route F A V v O ∧ Uses F A S z O
  opened : ∀ i, z i = true → ∃ a a', Between (F.doors.get i).border a a' ∧ a ∈ S ∧ a' ∈ S
  pulled : .pull ∈ A → ∀ i, z i = true → ∀ e b, OpensInto (F.doors.get i) e b → Both F S b
  single : ∀ i j b, F.DoorOccupies z i b → F.DoorOccupies z j b → i = j

end

section

variable {F : Floor} {A : Set Action}

theorem Route.mem {V : List Cell} {c : Cell} {O : List Door} (h : Route F A V c O) : c ∈ V := by
  cases h <;> simp

theorem Route.prefix {V : List Cell} {c : Cell} {O : List Door} (h : Route F A V c O) :
    ∀ v ∈ V, ∃ V' O', Route F A V' v O' ∧ O' ⊆ O := by
  induction h with
  | init => intro v hv; obtain rfl := List.mem_singleton.1 hv; exact ⟨_, _, .init, List.Subset.refl _⟩
  | walk h h1 h2 h3 h4 ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, _, .walk h h1 h2 h3 h4, List.Subset.refl _⟩
    · exact ih v hv
  | door h h1 h2 h3 h4 h5 h6 h7 h8 h9 ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, _, .door h h1 h2 h3 h4 h5 h6 h7 h8 h9, List.Subset.refl _⟩
    · obtain ⟨V', O', r, hs⟩ := ih v hv
      exact ⟨V', O', r, fun x hx => List.mem_cons_of_mem _ (hs hx)⟩

/-- The agent has been on both sides of every door of a route. -/
theorem Route.thresholds {V : List Cell} {c : Cell} {O : List Door} (h : Route F A V c O) :
    ∀ d ∈ O, ∀ a a', Between d.border a a' → a ∈ V ∧ a' ∈ V := by
  induction h with
  | init => simp
  | walk _ _ _ _ _ ih => exact fun d hd a a' hb => (ih d hd a a' hb).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  | door h _ _ h3 _ _ _ _ _ _ ih =>
    intro d hd a a' hb
    rcases List.mem_cons.1 hd with rfl | hd
    · rcases h3.unique hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨List.mem_cons_of_mem _ h.mem, List.mem_cons_self⟩
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ h.mem⟩
    · exact (ih d hd a a' hb).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem Route.lsteps {V : List Cell} {c : Cell} {O : List Door} (h : Route F A V c O) :
    Relation.ReflTransGen (LStep (· ∈ F.walls) F.doors A) (F.start, []) (c, O) := by
  induction h with
  | init => exact .refl
  | walk _ h1 h2 h3 _ ih => exact ih.tail (.walk h1 h2 h3)
  | door _ h1 h2 h3 h4 h5 h6 h7 h8 _ ih => exact (ih.tail (.open_ h1 h2 h3 h4 h6 h5)).tail (.walk h3 h7 h8)

theorem Both.mono {S S' : Set Cell} (hs : S ⊆ S') {b : Border} (h : Both F S b) : Both F S' b :=
  h.imp id fun h a a' hb => ⟨hs (h a a' hb).1, hs (h a a' hb).2⟩

theorem Freed.mono {S S' : Set Cell} (hs : S ⊆ S') {b : Border} (h : Freed F A S b) : Freed F A S' b :=
  ⟨h.1.mono hs, fun hp => by obtain ⟨a, a', h1, h2, h3⟩ := h.2 hp; exact ⟨a, a', h1, hs h2, hs h3⟩⟩

theorem both_of {S : Set Cell} {b : Border} {c c' : Cell} (hb : Between b c c') (h : c ∈ S) (h' : c' ∈ S) : Both F S b := by
  refine .inr fun a a' ha => ?_
  rcases hb.unique ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h, h'⟩
  · exact ⟨h', h⟩

theorem occupies_open {z : Fin F.doors.length → Bool} {i : Fin F.doors.length} {e : Cell} {b : Border} (h : z i = true)
    (ho : OpensInto (F.doors.get i) e b) : F.DoorOccupies z i b := by
  unfold Floor.DoorOccupies; rw [ite_eq_left h]; exact ⟨e, ho⟩

theorem occupies_closed {z : Fin F.doors.length → Bool} {i : Fin F.doors.length} (h : z i = false) :
    F.DoorOccupies z i (F.doors.get i).border := by
  unfold Floor.DoorOccupies; rw [ite_eq_right (by simp [h])]

theorem Known.sides {S : Set Cell} {z : Fin F.doors.length → Bool} (h : Known F A S z) {i : Fin F.doors.length} (hz : z i = true)
    {a a' : Cell} (hb : Between (F.doors.get i).border a a') : a ∈ S ∧ a' ∈ S := by
  obtain ⟨x, x', h1, h2, h3⟩ := h.opened i hz
  rcases h1.unique hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h2, h3⟩
  · exact ⟨h3, h2⟩

/-- If a border that no door occupies is blocked on a route, then its sides are known. -/
theorem Known.free {S : Set Cell} {z : Fin F.doors.length → Bool} (h : Known F A S z) {O : List Door} (hO : Uses F A S z O)
    {b : Border} (hf : ∀ i, ¬ F.DoorOccupies z i b) (ho : Occ F.doors O b) : Both F S b := by
  obtain ⟨d, hd, ⟨h1, e, h2⟩ | ⟨-, h2⟩⟩ := ho
  · obtain ⟨i, rfl, h3 | h3⟩ := hO d h1
    · exact absurd (occupies_open h3 h2) (hf i)
    · exact (h3 _ _ h2).1
  · obtain ⟨i, rfl⟩ := List.get_of_mem hd
    cases hz : z i with
    | false => exact absurd (h2 ▸ occupies_closed hz) (hf i)
    | true => exact .inr fun a a' hb => h.sides hz (h2 ▸ hb)

/-- Change the state of the doors and add cells. -/
theorem Uses.mono {S S' : Set Cell} {z z' : Fin F.doors.length → Bool} {O O' : List Door} (h : Uses F A S z O) (hO : O' ⊆ O)
    (hs : S ⊆ S') (hz : ∀ i, z i = true → z' i = true ∨ ∀ e b, OpensInto (F.doors.get i) e b → Freed F A S' b) :
    Uses F A S' z' O' := by
  intro d hd
  obtain ⟨i, rfl, h1 | h1⟩ := h d (hO hd)
  · exact ⟨i, rfl, hz i h1⟩
  · exact ⟨i, rfl, .inr fun e b ho => (h1 e b ho).mono hs⟩

/-- The agent walks to the next cell. -/
theorem Known.walk {S : Set Cell} {z : Fin F.doors.length → Bool} (h : Known F A S z) {c c' : Cell} {b : Border} (hc : c ∈ S)
    (hb : Between b c c') (hw : b ∉ F.walls) (hf : ∀ i, ¬ F.DoorOccupies z i b) : Known F A (insert c' S) z := by
  have hs : S ⊆ insert c' S := Set.subset_insert _ _
  have up : ∀ {O O'}, Uses F A S z O → O' ⊆ O → Uses F A (insert c' S) z O' := fun h hO => h.mono hO hs fun i hi => .inl hi
  refine ⟨fun v hv => ?_, fun i hi => ?_, fun hp i hi e b ho => (h.pulled hp i hi e b ho).mono hs, h.single⟩
  · by_cases hS : v ∈ S
    · obtain ⟨V, O, r, hO⟩ := h.route v hS
      exact ⟨V, O, r, up hO (List.Subset.refl _)⟩
    obtain rfl := (Set.mem_insert_iff.1 hv).resolve_right hS
    obtain ⟨V, O, r, hO⟩ := h.route c hc
    by_cases hV : v ∈ V
    · obtain ⟨V', O', r', hs⟩ := r.prefix v hV
      exact ⟨V', O', r', up hO hs⟩
    refine ⟨v :: V, O, .walk r hb hw (fun ho => ?_) hV, up hO (List.Subset.refl _)⟩
    exact hS (((h.free hO hf ho).resolve_left hw) c v hb).2
  · obtain ⟨a, a', h1, h2, h3⟩ := h.opened i hi
    exact ⟨a, a', h1, hs h2, hs h3⟩

/-- The agent opens a door. -/
theorem Known.open_ (inj : ∀ i j : Fin F.doors.length, (F.doors.get i).border = (F.doors.get j).border → i = j)
    (hW : ∀ d ∈ F.doors, d.border ∉ F.walls) {S : Set Cell} {z : Fin F.doors.length → Bool} (h : Known F A S z)
    {c c' e : Cell} {i : Fin F.doors.length} {b : Border} (hc : c ∈ S) (hz : z i = false)
    (hb : Between (F.doors.get i).border c c') (ho : OpensInto (F.doors.get i) e b) (hm : May A c c' e)
    (hf : ∀ j, ¬ F.DoorOccupies z j b) (hp : .pull ∈ A → Both F S b ∧ F.Apart) :
    Known F A (insert c' S) (Function.update z i true) := by
  have hs : S ⊆ insert c' S := Set.subset_insert _ _
  have hz' : ∀ j, z j = true → Function.update z i true j = true := by
    intro j hj
    by_cases hji : j = i
    · subst hji; simp
    · rwa [Function.update_of_ne hji]
  have up : ∀ {O O'}, Uses F A S z O → O' ⊆ O → Uses F A (insert c' S) (Function.update z i true) O' :=
    fun h hO => h.mono hO hs fun j hj => .inl (hz' j hj)
  have occ : ∀ j b', j ≠ i → F.DoorOccupies (Function.update z i true) j b' → F.DoorOccupies z j b' := by
    intro j b' hj h
    unfold Floor.DoorOccupies at h ⊢
    rwa [Function.update_of_ne hj] at h
  have occi : ∀ b', F.DoorOccupies (Function.update z i true) i b' → b' = b := by
    intro b' h
    unfold Floor.DoorOccupies at h
    rw [ite_eq_left (by simp)] at h
    obtain ⟨e', h⟩ := h
    exact (h.unique ho).2
  refine ⟨fun v hv => ?_, fun j hj => ?_, fun hA j hj e' b' ho' => ?_, fun j k b' h1 h2 => ?_⟩
  · by_cases hS : v ∈ S
    · obtain ⟨V, O, r, hO⟩ := h.route v hS
      exact ⟨V, O, r, up hO (List.Subset.refl _)⟩
    obtain rfl := (Set.mem_insert_iff.1 hv).resolve_right hS
    obtain ⟨V, O, r, hO⟩ := h.route c hc
    by_cases hV : v ∈ V
    · obtain ⟨V', O', r', hs⟩ := r.prefix v hV
      exact ⟨V', O', r', up hO hs⟩
    -- a door that stands in the way of the route has known sides
    by_cases hob : Occ F.doors O b
    · exfalso
      rcases hm with ⟨rfl, hA⟩ | ⟨-, hA⟩
      · obtain ⟨a, a', h1, h2, h3⟩ : ∃ a a', Between b a a' ∧ a ∈ S ∧ a' ∈ S := by
          obtain ⟨d, hd, ⟨h1, e, h2⟩ | ⟨-, h2⟩⟩ := hob
          · obtain ⟨j, rfl, h3 | h3⟩ := hO d h1
            · exact absurd (occupies_open h3 h2) (hf j)
            · exact (h3 _ _ h2).2 hA
          · obtain ⟨j, rfl⟩ := List.get_of_mem hd
            cases hzj : z j with
            | false => exact absurd (h2 ▸ occupies_closed hzj) (hf j)
            | true => exact h2 ▸ h.opened j hzj
        rcases swing_side ho h1 with rfl | rfl
        · exact hS h2
        · exact hS h3
      · have hap := (hp hA).2 _ (List.get_mem F.doors i)
        obtain ⟨d, hd, ⟨h1, e, h2⟩ | ⟨-, h2⟩⟩ := hob
        · by_cases hd' : F.doors.get i = d
          · exact hV ((r.thresholds d h1 _ _ (hd' ▸ hb)).2)
          · exact (hap d hd hd' _ _ ho).2 _ h2
        · by_cases hd' : F.doors.get i = d
          · exact swing_ne ho (hd' ▸ h2)
          · exact (hap d hd hd' _ _ ho).1 h2
    have hiO : F.doors.get i ∉ O := by
      intro hi
      exact hob ⟨_, List.get_mem _ _, .inl ⟨hi, e, ho⟩⟩
    refine ⟨v :: V, F.doors.get i :: O, .door r (List.get_mem _ _) hiO hb ho hm hob (hW _ (List.get_mem _ _)) ?_ hV, ?_⟩
    · rintro ⟨d, hd, ⟨h1, e1, h2⟩ | ⟨h1, h2⟩⟩
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact swing_ne h2 rfl
        · obtain ⟨j, rfl, h3 | h3⟩ := hO d h1
          · have := h.single i j _ (occupies_closed hz) (occupies_open h3 h2)
            subst this; rw [hz] at h3; exact absurd h3 (by simp)
          · exact hS (((h3 _ _ h2).1.resolve_left (hW _ (List.get_mem _ _))) c v hb).2
      · obtain ⟨j, rfl⟩ := List.get_of_mem hd
        exact h1 (by rw [inj j i h2]; exact List.mem_cons_self)
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨i, rfl, .inl (by simp)⟩
      · exact up hO (List.Subset.refl _) d hd
  · by_cases hji : j = i
    · subst hji; exact ⟨c, c', hb, hs hc, Set.mem_insert _ _⟩
    · rw [Function.update_of_ne hji] at hj
      obtain ⟨a, a', h1, h2, h3⟩ := h.opened j hj
      exact ⟨a, a', h1, hs h2, hs h3⟩
  · by_cases hji : j = i
    · subst hji; rw [(ho'.unique ho).2]; exact (hp hA).1.mono hs
    · rw [Function.update_of_ne hji] at hj
      exact (h.pulled hA j hj e' b' ho').mono hs
  · by_cases hj : j = i <;> by_cases hk : k = i
    · rw [hj, hk]
    · subst hj; exact absurd (occi _ h1 ▸ occ k b' hk h2) (hf k)
    · subst hk; exact absurd (occi _ h2 ▸ occ j b' hj h1) (hf j)
    · exact h.single j k b' (occ j b' hj h1) (occ k b' hk h2)

/-- The agent closes a door. -/
theorem Known.close {S : Set Cell} {z : Fin F.doors.length → Bool} (h : Known F A S z) {i : Fin F.doors.length}
    (hf : ∀ j, j ≠ i → ¬ F.DoorOccupies z j (F.doors.get i).border)
    (hp : ∀ e b, OpensInto (F.doors.get i) e b → Freed F A S b) : Known F A S (Function.update z i false) := by
  have hz : ∀ j, Function.update z i false j = true → z j = true := by
    intro j hj
    by_cases hji : j = i
    · subst hji; simp at hj
    · rwa [Function.update_of_ne hji] at hj
  have occ : ∀ j b', j ≠ i → F.DoorOccupies (Function.update z i false) j b' → F.DoorOccupies z j b' := by
    intro j b' hj h
    unfold Floor.DoorOccupies at h ⊢
    rwa [Function.update_of_ne hj] at h
  have occi : ∀ b', F.DoorOccupies (Function.update z i false) i b' → b' = (F.doors.get i).border := by
    intro b' h
    unfold Floor.DoorOccupies at h
    rw [ite_eq_right (by simp)] at h
    exact h.symm
  refine ⟨fun v hv => ?_, fun j hj => h.opened j (hz j hj), fun hA j hj => h.pulled hA j (hz j hj), fun j k b' h1 h2 => ?_⟩
  · obtain ⟨V, O, r, hO⟩ := h.route v hv
    refine ⟨V, O, r, hO.mono (List.Subset.refl _) (Set.Subset.refl _) fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; exact .inr hp
    · exact .inl (by rwa [Function.update_of_ne hji])
  · by_cases hj : j = i <;> by_cases hk : k = i
    · rw [hj, hk]
    · subst hj; exact absurd (occi _ h1 ▸ occ k b' hk h2) (hf k hk)
    · subst hk; exact absurd (occi _ h2 ▸ occ j b' hj h1) (hf j hj)
    · exact h.single j k b' (occ j b' hj h1) (occ k b' hk h2)

/-- **Every cell that can be reached with closing has a route without closing.** -/
theorem known (hA : ¬ (.push ∈ A ∧ .pull ∈ A)) (hP : .pull ∈ A → F.Apart) (hN : (F.doors.map Door.border).Nodup) (hW : ∀ d ∈ F.doors, d.border ∉ F.walls)
    {x : F.State} (h : Relation.ReflTransGen (F.StepOC A) (F.start, fun _ => false) x) : ∃ S, x.1 ∈ S ∧ Known F A S x.2 := by
  have inj : ∀ i j : Fin F.doors.length, (F.doors.get i).border = (F.doors.get j).border → i = j := by
    intro i j hij
    have := List.nodup_iff_injective_get.1 hN
    have e := @this ⟨i, by simp⟩ ⟨j, by simp⟩ (by simpa using hij)
    exact Fin.ext (by simpa using congrArg Fin.val e)
  induction h with
  | refl =>
    refine ⟨{F.start}, rfl, ?_, by simp, by simp, ?_⟩
    · rintro v rfl; exact ⟨_, _, .init, by simp [Uses]⟩
    · intro i j b h1 h2
      simp only [Floor.DoorOccupies, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact inj i j (h1.trans h2.symm)
  | tail _ hs ih =>
    obtain ⟨S, hc, h⟩ := ih
    cases hs with
    | step hs =>
      cases hs with
      | walk hb hf => exact ⟨_, Set.mem_insert _ _, h.walk hc hb hf.1 hf.2⟩
      | push ha hz hb ho hf =>
        exact ⟨_, Set.mem_insert_of_mem _ hc, h.open_ inj hW hc hz hb ho (.inl ⟨rfl, ha⟩) hf fun hp => absurd ⟨ha, hp⟩ hA⟩
      | @pull c c' z i b ha hz hb ho hf =>
        by_cases hw : b ∈ F.walls
        · exact ⟨_, Set.mem_insert_of_mem _ hc, h.open_ inj hW hc hz hb ho (.inr ⟨rfl, ha⟩) hf fun hp => ⟨.inl hw, hP hp⟩⟩
        by_cases hex : ∃ f, Between b c f
        · -- before opening the door, the agent could cross the border onto which it swings
          obtain ⟨f, hbf⟩ := hex
          have h' := h.walk hc hbf hw hf
          exact ⟨_, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc), h'.open_ inj hW (Set.mem_insert_of_mem _ hc) hz hb ho
            (.inr ⟨rfl, ha⟩) hf fun hp => ⟨both_of hbf (Set.mem_insert_of_mem _ hc) (Set.mem_insert _ _), hP hp⟩⟩
        · refine ⟨_, Set.mem_insert_of_mem _ hc, h.open_ inj hW hc hz hb ho (.inr ⟨rfl, ha⟩) hf fun hp => ⟨.inr fun a a' hab => ?_, hP hp⟩⟩
          rcases swing_side ho hab with rfl | rfl
          · exact absurd ⟨_, hab⟩ hex
          · exact absurd ⟨_, hab.symm⟩ hex
    | @pushShut c e z i b ha hz ho hb hw hf =>
      refine ⟨S, hc, h.close hf fun e' b' ho' => ?_⟩
      obtain ⟨rfl, rfl⟩ := ho'.unique ho
      obtain ⟨a, a', h1, h2, h3⟩ := h.opened i hz
      have he : e' ∈ S := by
        rcases opens_side ho h1 with rfl | rfl
        · exact h2
        · exact h3
      exact ⟨both_of hb hc he, fun _ => ⟨c, e', hb, hc, he⟩⟩
    | @pullShut e z i b ha hz ho hf => exact ⟨S, hc, h.close hf fun e' b' ho' => ⟨h.pulled ha i hz e' b' ho', fun hp => absurd ⟨hp, ha⟩ hA⟩⟩

/-- **Closing doors does not help** an agent who only pushes, or only pulls and the doors are apart. -/
theorem solvableOC_iff (hA : ¬ (.push ∈ A ∧ .pull ∈ A)) (hP : .pull ∈ A → F.Apart) (hN : (F.doors.map Door.border).Nodup)
    (hW : ∀ d ∈ F.doors, d.border ∉ F.walls) : F.SolvableOC A ↔ F.Solvable A := by
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨S, hc, hK⟩ := known hA hP hN hW h
    obtain ⟨V, O, r, -⟩ := hK.route _ hc
    exact solvable_of_lsteps hN r.lsteps
  · rintro ⟨z, h⟩
    exact ⟨z, Relation.ReflTransGen.mono (fun _ _ (hs : F.Step A _ _) => Floor.StepOC.step hs) _ _ h⟩

end

end Doors.Motion
