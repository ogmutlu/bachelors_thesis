import Doors.Motion.Runs

/-!
# Solutions of polynomial length

A solvable floor has a run without repeated states. The doors are only opened, so a run visits each
cell at most once between two openings.
-/

namespace Doors.Motion

/-! ### Chains -/

section

variable {σ : Type*} {r : σ → σ → Prop}

theorem exists_nodup_chain {a b : σ} (h : Relation.ReflTransGen r a b) :
    ∃ l, List.IsChain r (a :: l) ∧ (a :: l).Nodup ∧ b ∈ a :: l := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, by simp, by simp⟩
  | @head a c hac _ ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    by_cases ha : a ∈ c :: l
    · by_cases hb : a = b
      · exact ⟨[], by simp, by simp, by simp [hb]⟩
      obtain ⟨s, t, e⟩ := List.append_of_mem ha
      by_cases hbt : b ∈ a :: t
      · rw [e] at h1 h2
        exact ⟨t, (List.isChain_append.1 h1).2.1, (List.nodup_append.1 h2).2.1, hbt⟩
      · -- the target comes before the repetition
        have hbs : b ∈ s := by
          rw [e, List.mem_append] at h3
          exact h3.resolve_right hbt
        obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hbs
        cases s1 with
        | nil =>
          obtain ⟨rfl, -⟩ := List.cons.inj e
          exact ⟨[c], by simp [hac], by simpa using hb, by simp⟩
        | cons d s1 =>
          obtain ⟨rfl, e'⟩ := List.cons.inj e
          have h4 : List.IsChain r (c :: (s1 ++ [b])) := by
            rw [e] at h1
            have : (c :: s1 ++ b :: s2) ++ a :: t = (c :: (s1 ++ [b])) ++ (s2 ++ a :: t) := by simp
            rw [this] at h1
            exact (List.isChain_append.1 h1).1
          have h5 : (a :: c :: (s1 ++ [b])).Nodup := by
            rw [e] at h2
            have h2' : ((c :: (s1 ++ [b])) ++ (s2 ++ a :: t)).Nodup := by simpa using h2
            obtain ⟨n1, -, n3⟩ := List.nodup_append.1 h2'
            exact List.nodup_cons.2 ⟨fun hm => n3 a hm a (by simp) rfl, n1⟩
          exact ⟨_, List.isChain_cons_cons.2 ⟨hac, h4⟩, h5, by simp⟩
    · exact ⟨c :: l, List.isChain_cons_cons.2 ⟨hac, h1⟩, List.nodup_cons.2 ⟨ha, h2⟩, List.mem_cons_of_mem _ h3⟩

theorem reach_of_chain {a : σ} {l : List σ} (h : List.IsChain r (a :: l)) : ∀ b ∈ a :: l, Relation.ReflTransGen r a b := by
  induction l generalizing a with
  | nil => intro b hb; obtain rfl := List.mem_singleton.1 hb; exact .refl
  | cons c l ih =>
    intro b hb
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [.refl, .head h1 (ih h2 b hb)]

theorem chain_iff_zip {a : σ} {l : List σ} : List.IsChain r (a :: l) ↔ ∀ p ∈ (a :: l).zip l, r p.1 p.2 := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih => rw [List.isChain_cons_cons, List.zip_cons_cons, List.forall_mem_cons, ih]

end

/-! ### Runs with lists of open doors -/

theorem lsteps_of_solvable {F : Floor} {A : Set Action} (hN : (F.doors.map Door.border).Nodup) (h : F.Solvable A) :
    ∃ O, Relation.ReflTransGen (LStep (· ∈ F.walls) F.doors A) (F.start, []) (F.target, O) := by
  have hN' : F.doors.Nodup := hN.of_map _
  have key : ∀ x, Relation.ReflTransGen (F.Step A) (F.start, fun _ => false) x →
      ∃ O, Relation.ReflTransGen (LStep (· ∈ F.walls) F.doors A) (F.start, []) (x.1, O) ∧
        ∀ i, x.2 i = true ↔ F.doors.get i ∈ O := by
    intro x hx
    induction hx with
    | refl => exact ⟨[], .refl, by simp⟩
    | tail _ hs ih =>
      obtain ⟨O, h1, h2⟩ := ih
      have occ : ∀ {z : Fin F.doors.length → Bool} {b : Border}, (∀ i, z i = true ↔ F.doors.get i ∈ O) →
          (∀ j, ¬ F.DoorOccupies z j b) → ¬ Occ F.doors O b := by
        rintro z b hz hf ⟨d, hd, h⟩
        obtain ⟨i, rfl⟩ := List.get_of_mem hd
        refine hf i ?_
        unfold Floor.DoorOccupies
        rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [ite_eq_left ((hz i).2 h3)]; exact h4
        · rw [ite_eq_right (fun e => h3 ((hz i).1 e))]; exact h4
      have upd : ∀ {z : Fin F.doors.length → Bool} {i : Fin F.doors.length}, (∀ i, z i = true ↔ F.doors.get i ∈ O) →
          ∀ j, Function.update z i true j = true ↔ F.doors.get j ∈ F.doors.get i :: O := by
        intro z i hz j
        by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne hj, hz j, List.mem_cons]
          have : F.doors.get j ≠ F.doors.get i := fun e => hj (List.nodup_iff_injective_get.1 hN' e)
          simp only [this, false_or]
      cases hs with
      | walk hb hf => exact ⟨O, h1.tail (.walk hb hf.1 (occ h2 hf.2)), h2⟩
      | @push c c' z i b ha hz hb ho hf =>
        exact ⟨_, h1.tail (.open_ (List.get_mem _ i) (fun e => Bool.false_ne_true (hz.symm.trans ((h2 i).2 e))) hb ho (occ h2 hf) (.inl ⟨rfl, ha⟩)),
          upd h2⟩
      | @pull c c' z i b ha hz hb ho hf =>
        exact ⟨_, h1.tail (.open_ (List.get_mem _ i) (fun e => Bool.false_ne_true (hz.symm.trans ((h2 i).2 e))) hb ho (occ h2 hf) (.inr ⟨rfl, ha⟩)),
          upd h2⟩
  obtain ⟨z, hz⟩ := h
  obtain ⟨O, h1, -⟩ := key _ hz
  exact ⟨O, h1⟩

/-! ### The enclosing box -/

/-- The four sides of the box are walls that contain everything. -/
def BoxOk (F : Floor) (B : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  B.1.1 < B.2.1 ∧ B.1.2 < B.2.2 ∧
    (∀ x, B.1.1 ≤ x → x < B.2.1 → ⟨false, x, B.1.2⟩ ∈ F.walls ∧ ⟨false, x, B.2.2⟩ ∈ F.walls) ∧
    (∀ y, B.1.2 ≤ y → y < B.2.2 → ⟨true, B.1.1, y⟩ ∈ F.walls ∧ ⟨true, B.2.1, y⟩ ∈ F.walls) ∧
    (∀ b ∈ F.walls, b.InBox B.1.1 B.1.2 B.2.1 B.2.2) ∧ (∀ d ∈ F.doors, d.border.InBox B.1.1 B.1.2 B.2.1 B.2.2) ∧
    (∀ c ∈ [F.start, F.target], B.1.1 ≤ c.1 ∧ c.1 < B.2.1 ∧ B.1.2 ≤ c.2 ∧ c.2 < B.2.2)

theorem enclosed_iff {F : Floor} : F.Enclosed ↔ ∃ B, BoxOk F B :=
  ⟨fun ⟨x₀, y₀, x₁, y₁, h⟩ => ⟨((x₀, y₀), (x₁, y₁)), h⟩, fun ⟨B, h⟩ => ⟨_, _, _, _, h⟩⟩

theorem BoxOk.width {F : Floor} {B : (ℕ × ℕ) × (ℕ × ℕ)} (h : BoxOk F B) :
    B.2.1 - B.1.1 ≤ F.walls.length ∧ B.2.2 - B.1.2 ≤ F.walls.length := by
  constructor
  · have h1 : ((Finset.Ico B.1.1 B.2.1).image fun x => (⟨false, x, B.1.2⟩ : Border)) ⊆ F.walls.toFinset := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hx
      exact List.mem_toFinset.2 (h.2.2.1 x h2 h3).1
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ (fun a b e => by simpa using e), Nat.card_Ico] at h2
    exact h2.trans (List.toFinset_card_le _)
  · have h1 : ((Finset.Ico B.1.2 B.2.2).image fun y => (⟨true, B.1.1, y⟩ : Border)) ⊆ F.walls.toFinset := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hx
      exact List.mem_toFinset.2 (h.2.2.2.1 x h2 h3).1
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ (fun a b e => by simpa using e), Nat.card_Ico] at h2
    exact h2.trans (List.toFinset_card_le _)

/-- The cell lies in the box. -/
def InBoxCell (B : (ℕ × ℕ) × (ℕ × ℕ)) (c : Cell) : Prop := B.1.1 ≤ c.1 ∧ c.1 < B.2.1 ∧ B.1.2 ≤ c.2 ∧ c.2 < B.2.2

theorem BoxOk.stay {F : Floor} {B : (ℕ × ℕ) × (ℕ × ℕ)} (h : BoxOk F B) {b : Border} {c c' : Cell} (hc : InBoxCell B c)
    (hb : Between b c c') (hw : b ∉ F.walls) : InBoxCell B c' := by
  obtain ⟨-, -, h1, h2, -⟩ := h
  obtain ⟨c1, c2, c3, c4⟩ := hc
  rcases hb with hb | hb <;> cases hb <;> simp only at c1 c2 c3 c4 <;> simp only [InBoxCell]
  · rename_i x y
    refine ⟨by omega, ?_, c3, c4⟩
    by_contra hx
    have : x + 1 = B.2.1 := by omega
    exact hw (this ▸ (h2 y c3 c4).2)
  · rename_i x y
    refine ⟨c1, c2, by omega, ?_⟩
    by_contra hx
    have : y + 1 = B.2.2 := by omega
    exact hw (this ▸ (h1 x c1 c2).2)
  · rename_i x y
    refine ⟨?_, by omega, c3, c4⟩
    by_contra hx
    have : x + 1 = B.1.1 := by omega
    exact hw (this ▸ (h2 y c3 c4).1)
  · rename_i x y
    refine ⟨c1, c2, ?_, by omega⟩
    by_contra hx
    have : y + 1 = B.1.2 := by omega
    exact hw (this ▸ (h1 x c1 c2).1)

/-- What holds for all states of a run. -/
theorem lsteps_inv {F : Floor} {A : Set Action} {B : (ℕ × ℕ) × (ℕ × ℕ)} (h : BoxOk F B) {x : Cell × List Door}
    (hx : Relation.ReflTransGen (LStep (· ∈ F.walls) F.doors A) (F.start, []) x) :
    InBoxCell B x.1 ∧ x.2.Nodup ∧ x.2 ⊆ F.doors := by
  induction hx with
  | refl => exact ⟨h.2.2.2.2.2.2 _ (by simp), by simp, by simp⟩
  | tail _ hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    cases hs with
    | walk h1 h2 _ => exact ⟨h.stay i1 h1 h2, i2, i3⟩
    | open_ h1 h2 => exact ⟨i1, List.nodup_cons.2 ⟨h2, i2⟩, List.cons_subset.2 ⟨h1, i3⟩⟩

/-- **A run without repeated states is short.** -/
theorem chain_length_le {F : Floor} {A : Set Action} {B : (ℕ × ℕ) × (ℕ × ℕ)} (h : BoxOk F B)
    {l : List (Cell × List Door)} (hc : List.IsChain (LStep (· ∈ F.walls) F.doors A) ((F.start, []) :: l))
    (hn : ((F.start, ([] : List Door)) :: l).Nodup) :
    l.length ≤ F.walls.length * F.walls.length * (F.doors.length + 1) := by
  have inv := fun x hx => lsteps_inv h (reach_of_chain hc x hx)
  have suf : ((F.start, ([] : List Door)) :: l).Pairwise fun s s' => s.2 <:+ s'.2 := by
    have : List.IsChain (fun s s' : Cell × List Door => s.2 <:+ s'.2) ((F.start, []) :: l) := by
      refine hc.imp fun s s' hs => ?_
      cases hs with
      | walk => exact List.suffix_refl _
      | open_ => exact List.suffix_cons _ _
    have _tr : IsTrans (Cell × List Door) (fun s s' => s.2 <:+ s'.2) := ⟨fun _ _ _ h1 h2 => List.IsSuffix.trans h1 h2⟩
    exact List.isChain_iff_pairwise.1 this
  have inj : ∀ s ∈ (F.start, ([] : List Door)) :: l, ∀ s' ∈ (F.start, ([] : List Door)) :: l,
      (s.1, s.2.length) = (s'.1, s'.2.length) → s = s' := by
    have : ((F.start, ([] : List Door)) :: l).Pairwise fun s s' => (s.1, s.2.length) = (s'.1, s'.2.length) → s = s' :=
      suf.imp fun {s s'} (hs : s.2 <:+ s'.2) e => Prod.ext (Prod.mk.inj e).1 (hs.eq_of_length (Prod.mk.inj e).2)
    intro s hs s' hs' e
    have _sy : Std.Symm (fun s s' : Cell × List Door => (s.1, s.2.length) = (s'.1, s'.2.length) → s = s') :=
      ⟨fun _ _ h e => (h e.symm).symm⟩
    exact this.forall_of_forall (fun _ _ _ => rfl) hs hs' e
  have nd := hn.map_on inj
  have sub : (((F.start, ([] : List Door)) :: l).map fun s => (s.1, s.2.length)).toFinset ⊆
      (Finset.Ico B.1.1 B.2.1 ×ˢ Finset.Ico B.1.2 B.2.2) ×ˢ Finset.range (F.doors.length + 1) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨⟨i1, i2, i3, i4⟩, i5, i6⟩ := inv s hs
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
    exact ⟨⟨⟨i1, i2⟩, i3, i4⟩, Nat.lt_succ_of_le (i5.subperm i6).length_le⟩
  have card := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, List.length_cons, Finset.card_product, Finset.card_product,
    Nat.card_Ico, Nat.card_Ico, Finset.card_range] at card
  obtain ⟨w1, w2⟩ := h.width
  exact (Nat.le_succ _).trans (card.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul w1 w2)))

/-- **Solvable floors have short solutions.** -/
theorem solvable_iff_chain {F : Floor} {A : Set Action} {B : (ℕ × ℕ) × (ℕ × ℕ)} (h : BoxOk F B)
    (hN : (F.doors.map Door.border).Nodup) (hs : F.Solvable A) :
    ∃ l, List.IsChain (LStep (· ∈ F.walls) F.doors A) ((F.start, []) :: l) ∧
      (∃ s ∈ (F.start, []) :: l, s.1 = F.target) ∧ l.length ≤ F.walls.length * F.walls.length * (F.doors.length + 1) ∧
      ∀ s ∈ l, InBoxCell B s.1 ∧ s.2.Nodup ∧ s.2 ⊆ F.doors := by
  obtain ⟨O, hO⟩ := lsteps_of_solvable hN hs
  obtain ⟨l, h1, h2, h3⟩ := exists_nodup_chain hO
  exact ⟨l, h1, ⟨_, h3, rfl⟩, chain_length_le h h1 h2, fun s hs' =>
    lsteps_inv h (reach_of_chain h1 s (List.mem_cons_of_mem _ hs'))⟩

theorem solvable_of_chain {F : Floor} {A : Set Action} (hN : (F.doors.map Door.border).Nodup)
    {l : List (Cell × List Door)} (h : List.IsChain (LStep (· ∈ F.walls) F.doors A) ((F.start, []) :: l))
    (ht : ∃ s ∈ (F.start, ([] : List Door)) :: l, s.1 = F.target) : F.Solvable A := by
  obtain ⟨⟨c, O⟩, hs, rfl⟩ := ht
  exact solvable_of_lsteps hN (O := O) (reach_of_chain h _ hs)

end Doors.Motion
