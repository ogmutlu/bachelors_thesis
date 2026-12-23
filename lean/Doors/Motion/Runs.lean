import Doors.Motion

/-!
# Runs of the agent

The doors that are open are kept as a list. A solution can be shortened to one that never visits
a cell twice, as long as no door swings onto the threshold of a door.
-/

namespace Doors.Motion

/-- The door may be opened by an agent in the cell `c`, with `c'` on the other side. -/
def May (A : Set Action) (c c' e : Cell) : Prop := (e = c' ∧ .push ∈ A) ∨ (e = c ∧ .pull ∈ A)

/-- A door occupies the border `b` when exactly the doors in `O` are open. -/
def Occ (D O : List Door) (b : Border) : Prop :=
  ∃ d ∈ D, (d ∈ O ∧ ∃ c, OpensInto d c b) ∨ (d ∉ O ∧ d.border = b)

section

variable (wall : Border → Prop) (D : List Door) (A : Set Action)

/-- One action, with the list of the open doors. -/
inductive LStep : Cell × List Door → Cell × List Door → Prop
  | walk {c c' : Cell} {O : List Door} {b : Border} : Between b c c' → ¬ wall b → ¬ Occ D O b → LStep (c, O) (c', O)
  | open_ {c c' e : Cell} {O : List Door} {d : Door} {b : Border} : d ∈ D → d ∉ O → Between d.border c c' →
      OpensInto d e b → ¬ Occ D O b → May A c c' e → LStep (c, O) (c, d :: O)

/-- A run that visits no cell twice. The first list contains the visited cells. -/
inductive SimpleRun (s : Cell) : List Cell → Cell → List Door → Prop
  | init : SimpleRun s [s] s []
  | walk {V : List Cell} {c c' : Cell} {O : List Door} {b : Border} : SimpleRun s V c O → Between b c c' →
      ¬ wall b → ¬ Occ D O b → c' ∉ V → SimpleRun s (c' :: V) c' O
  | open_ {V : List Cell} {c c' e : Cell} {O : List Door} {d : Door} {b : Border} : SimpleRun s V c O → d ∈ D →
      d ∉ O → Between d.border c c' → OpensInto d e b → ¬ Occ D O b → May A c c' e → SimpleRun s V c (d :: O)

end

theorem OpensInto.unique {d : Door} {c c' : Cell} {b b' : Border} (h : OpensInto d c b) (h' : OpensInto d c' b') :
    c = c' ∧ b = b' := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

theorem Between.symm {b : Border} {c c' : Cell} (h : Between b c c') : Between b c' c := Or.symm h

theorem Between.unique {b : Border} {c c' a a' : Cell} (h : Between b c c') (h' : Between b a a') :
    (a = c ∧ a' = c') ∨ (a = c' ∧ a' = c) := by
  rcases h with h | h <;> cases h <;> rcases h' with h' | h' <;> cases h' <;> simp

section

variable {wall : Border → Prop} {D : List Door} {A : Set Action} {s : Cell}

/-- Every visited cell has its own simple run. -/
theorem SimpleRun.prefix {V : List Cell} {c : Cell} {O : List Door} (h : SimpleRun wall D A s V c O) :
    ∀ v ∈ V, ∃ V' O', SimpleRun wall D A s V' v O' ∧ O' ⊆ O := by
  induction h with
  | init => intro v hv; obtain rfl := List.mem_singleton.1 hv; exact ⟨_, _, .init, List.Subset.refl _⟩
  | walk h h1 h2 h3 h4 ih =>
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, _, .walk h h1 h2 h3 h4, List.Subset.refl _⟩
    · exact ih v hv
  | open_ h h1 h2 h3 h4 h5 h6 ih =>
    intro v hv
    obtain ⟨V', O', r, e⟩ := ih v hv
    exact ⟨V', O', r, List.subset_cons_of_subset _ e⟩

theorem SimpleRun.mem {V : List Cell} {c : Cell} {O : List Door} (h : SimpleRun wall D A s V c O) : c ∈ V := by
  induction h with
  | init => simp
  | walk => simp
  | open_ _ _ _ _ _ _ _ ih => exact ih

end

/-- **A solution can be made simple.** -/
theorem exists_simpleRun {F : Floor} {A : Set Action} (hN : (F.doors.map Door.border).Nodup)
    (hD : ∀ d ∈ F.doors, ∀ d' ∈ F.doors, ∀ e b, OpensInto d e b → d'.border ≠ b) (h : F.Solvable A) :
    ∃ V O, SimpleRun (· ∈ F.walls) F.doors A F.start V F.target O := by
  have inj : ∀ i j : Fin F.doors.length, (F.doors.get i).border = (F.doors.get j).border → i = j := by
    intro i j hij
    have := List.nodup_iff_injective_get.1 hN
    have e := @this ⟨i, by simp⟩ ⟨j, by simp⟩ (by simpa using hij)
    exact Fin.ext (by simpa using congrArg Fin.val e)
  let S : Cell → (Fin F.doors.length → Bool) → Prop := fun c z =>
    ∃ V O, SimpleRun (· ∈ F.walls) F.doors A F.start V c O ∧ ∀ d ∈ O, ∃ i, F.doors.get i = d ∧ z i = true
  have key : ∀ x : F.State, Relation.ReflTransGen (F.Step A) (F.start, fun _ => false) x → S x.1 x.2 ∧
      (∀ i, x.2 i = true → ∃ a a' e b, Between (F.doors.get i).border a a' ∧ OpensInto (F.doors.get i) e b ∧
        May A a a' e ∧ S a x.2) ∧
      ∀ i j e e' b, x.2 i = true → x.2 j = true → OpensInto (F.doors.get i) e b → OpensInto (F.doors.get j) e' b →
        i = j := by
    intro x hx
    induction hx with
    | refl => exact ⟨⟨_, _, .init, by simp⟩, by simp, by simp⟩
    | tail _ hs ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      -- opening a door
      have opened : ∀ {c c' e : Cell} {z : Fin F.doors.length → Bool} {i : Fin F.doors.length} {b : Border},
          S c z → (∀ i, z i = true → ∃ a a' e b, Between (F.doors.get i).border a a' ∧ OpensInto (F.doors.get i) e b ∧
            May A a a' e ∧ S a z) →
          (∀ i j e e' b, z i = true → z j = true → OpensInto (F.doors.get i) e b → OpensInto (F.doors.get j) e' b →
            i = j) → z i = false → Between (F.doors.get i).border c c' →
          OpensInto (F.doors.get i) e b → (∀ j, ¬ F.DoorOccupies z j b) → May A c c' e →
          S c (Function.update z i true) ∧ (∀ k, Function.update z i true k = true → ∃ a a' e b,
            Between (F.doors.get k).border a a' ∧ OpensInto (F.doors.get k) e b ∧ May A a a' e ∧
              S a (Function.update z i true)) ∧
          ∀ k j e e' b, Function.update z i true k = true → Function.update z i true j = true →
            OpensInto (F.doors.get k) e b → OpensInto (F.doors.get j) e' b → k = j := by
        intro c c' e z i b h1 h2 h3 hz hb ho hf hm
        have mono : ∀ a, S a z → S a (Function.update z i true) := by
          rintro a ⟨V, O, r, hO⟩
          refine ⟨V, O, r, fun d hd => ?_⟩
          obtain ⟨j, e1, e2⟩ := hO d hd
          refine ⟨j, e1, ?_⟩
          by_cases hj : j = i
          · subst hj; simp
          · rw [Function.update_of_ne hj]; exact e2
        have fresh : ∀ j e', z j = true → ¬ OpensInto (F.doors.get j) e' b := by
          intro j e' hj hj'
          refine hf j ?_
          unfold Floor.DoorOccupies
          rw [ite_eq_left hj]
          exact ⟨e', hj'⟩
        refine ⟨mono c h1, fun k hk => ?_, fun k j e1 e2 b' hk hj o1 o2 => ?_⟩
        · by_cases hki : k = i
          · subst hki
            exact ⟨c, c', e, b, hb, ho, hm, mono c h1⟩
          · rw [Function.update_of_ne hki] at hk
            obtain ⟨a, a', e', b', q1, q2, q3, q4⟩ := h2 k hk
            exact ⟨a, a', e', b', q1, q2, q3, mono a q4⟩
        · by_cases hki : k = i <;> by_cases hji : j = i
          · rw [hki, hji]
          · subst hki
            rw [Function.update_of_ne hji] at hj
            obtain ⟨-, rfl⟩ := o1.unique ho
            exact absurd o2 (fresh j _ hj)
          · subst hji
            rw [Function.update_of_ne hki] at hk
            obtain ⟨-, rfl⟩ := o2.unique ho
            exact absurd o1 (fresh k _ hk)
          · rw [Function.update_of_ne hki] at hk
            rw [Function.update_of_ne hji] at hj
            exact h3 k j e1 e2 b' hk hj o1 o2
      cases hs with
      | @walk c c' z b hb hf =>
        refine ⟨?_, i2, i3⟩
        obtain ⟨V, O, r, hO⟩ := i1
        have open_ne : ∀ d ∈ O, ∀ e, ¬ OpensInto d e b := by
          intro d hd e he
          obtain ⟨i, rfl, hi⟩ := hO d hd
          refine hf.2 i ?_
          unfold Floor.DoorOccupies
          rw [ite_eq_left hi]
          exact ⟨e, he⟩
        by_cases hv : c' ∈ V
        · obtain ⟨V', O', r', hs⟩ := r.prefix c' hv
          exact ⟨V', O', r', fun d hd => hO d (hs hd)⟩
        by_cases ho : Occ F.doors O b
        · obtain ⟨d, hd, ⟨h1, e, h2⟩ | ⟨h1, h2⟩⟩ := ho
          · exact absurd h2 (open_ne d h1 e)
          · obtain ⟨j, rfl⟩ := List.get_of_mem hd
            have hj : z j = true := by
              by_contra hj
              refine hf.2 j ?_
              unfold Floor.DoorOccupies
              rw [ite_eq_right hj]
              exact h2
            obtain ⟨a, a', e, t, q1, q2, q3, q4⟩ := i2 j hj
            rw [h2] at q1
            rcases hb.unique q1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have no : ¬ Occ F.doors O t := by
                rintro ⟨k, hk, ⟨k1, e', k2⟩ | ⟨k1, k2⟩⟩
                · obtain ⟨i, rfl, hi⟩ := hO k k1
                  exact h1 (i3 i j e' e t hi hj k2 q2 ▸ k1)
                · exact hD _ hd _ hk _ _ q2 k2
              refine ⟨a' :: V, F.doors.get j :: O, .walk (.open_ r hd h1 (h2 ▸ hb) q2 no q3) hb hf.1 ?_ hv, ?_⟩
              · rintro ⟨k, hk, ⟨k1, e', k2⟩ | ⟨k1, k2⟩⟩
                · rcases List.mem_cons.1 k1 with rfl | k1
                  · exact hD _ hd _ hd _ _ k2 h2
                  · exact open_ne k k1 e' k2
                · obtain ⟨i, rfl⟩ := List.get_of_mem hk
                  have := inj i j (k2.trans h2.symm)
                  subst this
                  exact k1 (List.mem_cons_self ..)
              · intro d hd'
                rcases List.mem_cons.1 hd' with rfl | hd'
                · exact ⟨j, rfl, hj⟩
                · exact hO d hd'
            · exact q4
        · exact ⟨c' :: V, O, .walk r hb hf.1 ho hv, hO⟩
      | @push c c' z i b ha hz hb ho hf => exact opened i1 i2 i3 hz hb ho hf (.inl ⟨rfl, ha⟩)
      | @pull c c' z i b ha hz hb ho hf => exact opened i1 i2 i3 hz hb ho hf (.inr ⟨rfl, ha⟩)
  obtain ⟨z, hz⟩ := h
  obtain ⟨V, O, r, -⟩ := (key _ hz).1
  exact ⟨V, O, r⟩

/-- Runs with lists of open doors are runs of the agent. -/
theorem solvable_of_lsteps {F : Floor} {A : Set Action} (hN : (F.doors.map Door.border).Nodup) {O : List Door}
    (h : Relation.ReflTransGen (LStep (· ∈ F.walls) F.doors A) (F.start, []) (F.target, O)) : F.Solvable A := by
  have hN' : F.doors.Nodup := hN.of_map _
  have occ : ∀ (O : List Door) (b : Border), ¬ Occ F.doors O b →
      ∀ i, ¬ F.DoorOccupies (fun j => decide (F.doors.get j ∈ O)) i b := by
    intro O b h i hi
    unfold Floor.DoorOccupies at hi
    by_cases ho : F.doors.get i ∈ O
    · rw [ite_eq_left (by simpa using ho)] at hi
      exact h ⟨_, List.get_mem _ _, .inl ⟨ho, hi⟩⟩
    · rw [ite_eq_right (by simpa using ho)] at hi
      exact h ⟨_, List.get_mem _ _, .inr ⟨ho, hi⟩⟩
  have key : ∀ x, Relation.ReflTransGen (LStep (· ∈ F.walls) F.doors A) (F.start, []) x →
      Relation.ReflTransGen (F.Step A) (F.start, fun _ => false) (x.1, fun j => decide (F.doors.get j ∈ x.2)) := by
    intro x hx
    induction hx with
    | refl => simpa using Relation.ReflTransGen.refl
    | tail _ hs ih =>
      refine ih.tail ?_
      cases hs with
      | walk h1 h2 h3 => exact .walk h1 ⟨h2, occ _ _ h3⟩
      | @open_ c c' e O d b h1 h2 h3 h4 h5 h6 =>
        obtain ⟨i, rfl⟩ := List.get_of_mem h1
        have e1 : (fun j => decide (F.doors.get j ∈ F.doors.get i :: O)) =
            Function.update (fun j => decide (F.doors.get j ∈ O)) i true := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · rw [Function.update_of_ne hj]
            have : F.doors.get j ≠ F.doors.get i := fun e => hj (List.nodup_iff_injective_get.1 hN' e)
            simp only [List.mem_cons, this, false_or]
        simp only [e1]
        rcases h6 with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
        · exact .push ha (by simpa using h2) h3 h4 (occ _ _ h5)
        · exact .pull ha (by simpa using h2) h3 h4 (occ _ _ h5)
  exact ⟨_, key _ h⟩

end Doors.Motion
