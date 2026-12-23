import Doors.Tiles.PlanTiles
import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.PlaneWord.Reduction
import CslibFrontier.Computability.Complexity.Problems.NCL.Planar.PlaneWord.Reachability

/-!
# The order of the edges of a planar constraint graph

The library describes planar constraint graphs by words: every layer takes some neighbouring strands and
replaces them by new ones, with one vertex in between. We list all edges from left to right by inserting
the new edges directly behind the last strand that the layer takes. Then the edges that pass by a vertex
are never between its three edges.
-/

namespace Doors.Tiles

open Cslib.Complexity Cslib.Complexity.NCL

/-- The vertex `t` has the edge `e`, which points into it if its bit is `d`. -/
def HasAt (vs : List (Vertex ℕ)) (t e : ℕ) (d : Bool) : Prop :=
  ∃ v, vs[t]? = some v ∧ ∃ w, (⟨⟨e, d⟩, w⟩ : WeightedPort ℕ) ∈ v.ports

theorem HasAt.lt {vs : List (Vertex ℕ)} {t e : ℕ} {d : Bool} (h : HasAt vs t e d) : t < vs.length :=
  let ⟨_, h, _⟩ := h
  (List.getElem?_eq_some_iff.1 h).1

/-- Insert new entries behind the entry `anchor - 1`, or in front if `anchor = 0`. -/
def insertAfter (T : List ℕ) (i : ℕ × List ℕ) : List ℕ :=
  T.take (if i.1 = 0 then 0 else T.idxOf (i.1 - 1) + 1) ++ i.2 ++
    T.drop (if i.1 = 0 then 0 else T.idxOf (i.1 - 1) + 1)

/-- Where a layer inserts its new edges, and the new edges. -/
def layerInfo (st : Word.State) : Slice → ℕ × List ℕ
  | .gen k a b _ => (if k + a.length = 0 then 0 else st.wires.getD (k + a.length - 1) 0 + 1,
      List.range' st.next b.length)
  | .swap _ => (0, [])

/-- The insertions of all layers. -/
def infos : Word.State → Word → List (ℕ × List ℕ)
  | _, [] => []
  | st, sl :: w => layerInfo st sl :: infos (sl.run st) w

/-- All edges from left to right. -/
def order (w : Word) : List ℕ := (infos ⟨[], 0, []⟩ w).foldl insertAfter []

theorem sublist_insertAfter (T : List ℕ) (i : ℕ × List ℕ) : T.Sublist (insertAfter T i) := by
  unfold insertAfter
  conv_lhs => rw [← List.take_append_drop (if i.1 = 0 then 0 else T.idxOf (i.1 - 1) + 1) T]
  exact (List.sublist_append_left _ _).append (.refl _)

theorem mem_insertAfter {T : List ℕ} {i : ℕ × List ℕ} {e : ℕ} :
    e ∈ insertAfter T i ↔ e ∈ T ∨ e ∈ i.2 := by
  unfold insertAfter
  conv_rhs => rw [← List.take_append_drop (if i.1 = 0 then 0 else T.idxOf (i.1 - 1) + 1) T]
  simp only [List.mem_append]; tauto

theorem nodup_insertAfter {T : List ℕ} {i : ℕ × List ℕ} (hT : T.Nodup) (hi : i.2.Nodup)
    (h : ∀ e ∈ i.2, e ∉ T) : (insertAfter T i).Nodup := by
  have hp : (insertAfter T i).Perm (T ++ i.2) := by
    unfold insertAfter
    conv_rhs => rw [← List.take_append_drop (if i.1 = 0 then 0 else T.idxOf (i.1 - 1) + 1) T]
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  rw [hp.nodup_iff, List.nodup_append]
  exact ⟨hT, hi, fun a ha b hb hab => h b hb (hab ▸ ha)⟩

/-- Strands before and behind the insertion stay on their sides. -/
theorem insert_split {T u v : List ℕ} {i : ℕ × List ℕ} (hT : T.Nodup) (h : (u ++ v).Sublist T)
    (hi : (u = [] ∧ i.1 = 0) ∨ ∃ u' s, u = u' ++ [s] ∧ i.1 = s + 1) :
    (u ++ i.2 ++ v).Sublist (insertAfter T i) := by
  unfold insertAfter
  rcases hi with ⟨rfl, hi⟩ | ⟨u', s, rfl, hi⟩
  · simpa [hi] using h
  · rw [ite_eq_right (by omega), hi, Nat.add_sub_cancel]
    obtain ⟨r, r₂, rfl, h1, h2⟩ := List.append_sublist_iff.1 h
    obtain ⟨x, y, rfl, h3, h4⟩ := List.append_sublist_iff.1 h1
    obtain ⟨y₁, y₂, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h4)
    have e : (x ++ (y₁ ++ s :: y₂) ++ r₂) = (x ++ y₁) ++ s :: (y₂ ++ r₂) := by simp
    rw [e] at hT ⊢
    have hs : s ∉ x ++ y₁ := fun hs => by
      rw [List.nodup_append] at hT
      exact hT.2.2 s hs s (by simp) rfl
    have hidx : ((x ++ y₁) ++ s :: (y₂ ++ r₂)).idxOf s = (x ++ y₁).length := by
      rw [List.idxOf_append_of_notMem hs]; simp
    rw [hidx]
    have e1 : ((x ++ y₁) ++ s :: (y₂ ++ r₂)).take ((x ++ y₁).length + 1) = (x ++ y₁) ++ [s] := by
      rw [List.take_length_add_append]; simp
    have e2 : ((x ++ y₁) ++ s :: (y₂ ++ r₂)).drop ((x ++ y₁).length + 1) = y₂ ++ r₂ := by
      rw [List.drop_length_add_append]; simp
    rw [e1, e2]
    refine List.Sublist.append (List.Sublist.append ?_ (.refl _)) ?_
    · exact List.Sublist.append (h3.trans (List.sublist_append_left _ _)) (.refl _)
    · exact h2.trans (List.sublist_append_right _ _)

/-- What we know after some layers. -/
structure OrderInv (st : Word.State) (T : List ℕ) : Prop where
  nodup : T.Nodup
  mem : ∀ e, e ∈ T ↔ e < st.next
  sub : st.wires.Sublist T
  bound : ∀ t e d, HasAt st.verts t e d → e < st.next
  created : ∀ e < st.next, ∃ t, HasAt st.verts t e false
  alive : ∀ e < st.next, e ∈ st.wires ∨ ∃ t, HasAt st.verts t e true
  below : ∀ t e, HasAt st.verts t e true → ∃ s < t, HasAt st.verts s e false
  star : ∀ t < st.verts.length, ∃ pre inc post : List ℕ, (pre ++ inc ++ post).Sublist T ∧
    inc.length = 3 ∧ (∀ e, (∃ d, HasAt st.verts t e d) ↔ e ∈ inc) ∧
    ∀ f, (∃ s < t, HasAt st.verts s f false) → (∀ s < t, ¬ HasAt st.verts s f true) →
      f ∈ pre ∨ f ∈ inc ∨ f ∈ post

/-- The facts about a layer that the check of the library guarantees. -/
theorem layer_facts {sl : Slice} (h : sl.checkPlane = true) : ∃ k a b v, sl = .gen k a b [v] ∧
    a.length + b.length = 3 ∧ v.ports.Perm (Diagram.genVertex a b 0).ports := by
  cases sl with
  | swap k => cases h
  | gen k a b vs =>
    simp only [Slice.checkPlane, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h.1
    have hs := h.2
    simp only [Prim.checkStandard, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hs
    have hp : v.ports.Perm (Diagram.genVertex a b 0).ports := by
      simpa only [Prim.interp, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        of_decide_eq_true hs.2.2
    have hv : v.ports.length = 3 := by
      rcases (Vertex.checkAndOr_eq_true_iff v).mp hs.1 with ⟨a, b, c, _, hp⟩ | ⟨a, b, c, _, hp⟩ <;>
        exact hp.length_eq
    refine ⟨k, a, b, v, rfl, ?_, hp⟩
    have hh := hp.length_eq
    simp only [Diagram.genVertex, List.length_append, List.length_map, List.length_finRange] at hh
    omega

theorem layer_ports {k c : ℕ} {a b : List Color} {v : Vertex (Fin a.length ⊕ Fin b.length)} {u : List ℕ}
    (hp : v.ports.Perm (Diagram.genVertex a b 0).ports) (hk : k + a.length ≤ u.length) {e : ℕ} {d : Bool} :
    (∃ w, (⟨⟨e, d⟩, w⟩ : WeightedPort ℕ) ∈ (v.map
        (Sum.elim (fun i : Fin a.length => u.getD (k + i) 0) (fun j : Fin b.length => c + j))).ports) ↔
      (d = true ∧ e ∈ (u.drop k).take a.length) ∨ (d = false ∧ e ∈ List.range' c b.length) := by
  have hu : e ∈ (u.drop k).take a.length ↔ ∃ i : Fin a.length, u.getD (k + i) 0 = e := by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < a.length := by rw [List.length_take] at hi; omega
      refine ⟨⟨i, hi'⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp only; omega)]; simp
    · rintro ⟨i, rfl⟩
      have := i.2
      refine ⟨i, by rw [List.length_take, List.length_drop]; omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega)]; simp
  have hr : e ∈ List.range' c b.length ↔ ∃ j : Fin b.length, c + j = e := by
    rw [List.mem_range'_1]
    exact ⟨fun h => ⟨⟨e - c, by omega⟩, by simp only; omega⟩, fun ⟨j, h⟩ => by have := j.2; omega⟩
  rw [hu, hr]
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨p, hq, he⟩ := List.mem_map.1 h
    rcases List.mem_append.1 (hp.mem_iff.1 hq) with hq | hq <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq <;>
      simp only [WeightedPort.map, Port.map, Sum.elim_inl, Sum.elim_inr, WeightedPort.mk.injEq,
        Port.mk.injEq] at he
    · exact .inl ⟨he.1.2.symm, i, he.1.1⟩
    · exact .inr ⟨he.1.2.symm, i, he.1.1⟩
  · rintro (⟨rfl, i, rfl⟩ | ⟨rfl, i, rfl⟩)
    · exact ⟨_, List.mem_map.2 ⟨_, hp.mem_iff.2 (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_finRange i))), rfl⟩⟩
    · exact ⟨_, List.mem_map.2 ⟨_, hp.mem_iff.2 (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_finRange i))), rfl⟩⟩

theorem hasAt_append {vs : List (Vertex ℕ)} {v : Vertex ℕ} {t e : ℕ} {d : Bool} :
    HasAt (vs ++ [v]) t e d ↔ HasAt vs t e d ∨
      (t = vs.length ∧ ∃ w, (⟨⟨e, d⟩, w⟩ : WeightedPort ℕ) ∈ v.ports) := by
  unfold HasAt
  rcases Nat.lt_trichotomy t vs.length with h | h | h
  · rw [List.getElem?_append_left h]
    simp [h.ne]
  · subst h
    simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]
    simp [h.ne']

/-- **One layer.** -/
theorem OrderInv.step {st : Word.State} {T : List ℕ} (I : OrderInv st T) {sl : Slice}
    (h : sl.checkPlane = true) (hk : ∀ k a b vs, sl = .gen k a b vs → k + a.length ≤ st.wires.length) :
    OrderInv (sl.run st) (insertAfter T (layerInfo st sl)) := by
  obtain ⟨k, a, b, v, rfl, harity, hp⟩ := layer_facts h
  have hk := hk k a b _ rfl
  obtain ⟨u, c, vs⟩ := st
  simp only at hk
  set v' := v.map (Sum.elim (fun i : Fin a.length => u.getD (k + i) 0) (fun j : Fin b.length => c + j))
    with hv'
  have hrun : (Slice.gen k a b [v]).run ⟨u, c, vs⟩ =
      ⟨u.take k ++ List.range' c b.length ++ u.drop (k + a.length), c + b.length, vs ++ [v']⟩ := by
    have : List.ofFn (fun j : Fin b.length => c + (j : ℕ)) = List.range' c b.length := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [Slice.run, this]; rfl
  have hports {t e d} : HasAt (vs ++ [v']) t e d ↔ HasAt vs t e d ∨ (t = vs.length ∧
      ((d = true ∧ e ∈ (u.drop k).take a.length) ∨ (d = false ∧ e ∈ List.range' c b.length))) := by
    rw [hasAt_append, hv', layer_ports hp hk]
  have hold {t e d} (ht : t < vs.length) : HasAt (vs ++ [v']) t e d ↔ HasAt vs t e d := by
    rw [hports]; exact or_iff_left fun h => ht.ne h.1
  have hr {e : ℕ} : e ∈ List.range' c b.length ↔ c ≤ e ∧ e < c + b.length := List.mem_range'_1
  have hinfo : layerInfo ⟨u, c, vs⟩ (.gen k a b [v]) =
      (if k + a.length = 0 then 0 else u.getD (k + a.length - 1) 0 + 1, List.range' c b.length) := rfl
  have hu : u.take k ++ (u.drop k).take a.length = u.take (k + a.length) := List.take_add.symm
  have husub : ∀ e ∈ u, e < c := fun e he => (I.mem e).1 (I.sub.subset he)
  -- the strands and the new edges in the new order
  have hall : (u.take (k + a.length) ++ List.range' c b.length ++ u.drop (k + a.length)).Sublist
      (insertAfter T (layerInfo ⟨u, c, vs⟩ (.gen k a b [v]))) := by
    refine insert_split (i := layerInfo ⟨u, c, vs⟩ (.gen k a b [v])) I.nodup
      (by rw [List.take_append_drop]; exact I.sub) ?_
    rw [hinfo]
    by_cases h0 : k + a.length = 0
    · exact .inl ⟨by rw [h0, List.take_zero], by simp [h0]⟩
    · refine .inr ⟨u.take (k + a.length - 1), u.getD (k + a.length - 1) 0, ?_, ite_eq_right h0⟩
      rw [List.getD_eq_getElem _ _ (by omega)]
      conv_lhs => rw [show k + a.length = (k + a.length - 1) + 1 by omega]
      rw [List.take_succ_eq_append_getElem (by omega)]
  have hT := sublist_insertAfter T (layerInfo ⟨u, c, vs⟩ (.gen k a b [v]))
  rw [hrun]
  exact {
    nodup := nodup_insertAfter I.nodup (by rw [hinfo]; exact List.nodup_range') fun e he heT => by
      rw [hinfo] at he
      have := (I.mem e).1 heT
      have := (hr.1 he).1
      simp only at *; omega
    mem := fun e => by
      rw [mem_insertAfter, I.mem, hinfo, hr]; simp only; omega
    sub := by
      refine List.Sublist.trans ?_ hall
      refine List.Sublist.append (List.Sublist.append ?_ (.refl _)) (.refl _)
      rw [← hu]; exact List.sublist_append_left _ _
    bound := fun t e d he => by
      simp only
      rcases hports.1 he with h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
      · have := I.bound t e d h; simp only at this; omega
      · have := husub e (List.mem_of_mem_drop (List.mem_of_mem_take h)); omega
      · exact (hr.1 h).2
    created := fun e he => by
      simp only at he ⊢
      by_cases hc : e < c
      · obtain ⟨t, ht⟩ := I.created e hc
        exact ⟨t, hports.2 (.inl ht)⟩
      · exact ⟨vs.length, hports.2 (.inr ⟨rfl, .inr ⟨rfl, hr.2 (by omega)⟩⟩)⟩
    alive := fun e he => by
      simp only at he ⊢
      by_cases hc : e < c
      · rcases I.alive e hc with h | ⟨t, ht⟩
        · simp only at h
          rw [← List.take_append_drop (k + a.length) u, ← hu, List.mem_append, List.mem_append] at h
          rcases h with (h | h) | h
          · exact .inl (by simp [h])
          · exact .inr ⟨vs.length, hports.2 (.inr ⟨rfl, .inl ⟨rfl, h⟩⟩)⟩
          · exact .inl (by simp [h])
        · exact .inr ⟨t, hports.2 (.inl ht)⟩
      · exact .inl (List.mem_append_left _ (List.mem_append_right _ (hr.2 (by omega))))
    below := fun t e he => by
      simp only at he ⊢
      rcases hports.1 he with h | ⟨rfl, ⟨-, h⟩ | ⟨h, -⟩⟩
      · obtain ⟨s, hs, h⟩ := I.below t e h
        exact ⟨s, hs, hports.2 (.inl h)⟩
      · obtain ⟨s, hs⟩ := I.created e (husub e (List.mem_of_mem_drop (List.mem_of_mem_take h)))
        exact ⟨s, hs.lt, hports.2 (.inl hs)⟩
      · exact absurd h (by decide)
    star := fun t ht => by
      simp only [List.length_append, List.length_singleton] at ht ⊢
      by_cases htn : t < vs.length
      · obtain ⟨pre, inc, post, h1, h2, h3, h4⟩ := I.star t htn
        refine ⟨pre, inc, post, h1.trans hT, h2, fun e => ?_, fun f hf hf' => h4 f ?_ ?_⟩
        · rw [← h3 e]; exact exists_congr fun d => hold htn
        · obtain ⟨s, hs, h⟩ := hf
          exact ⟨s, hs, (hold (hs.trans htn)).1 h⟩
        · exact fun s hs h => hf' s hs ((hold (hs.trans htn)).2 h)
      · obtain rfl : t = vs.length := by omega
        refine ⟨u.take k, (u.drop k).take a.length ++ List.range' c b.length, u.drop (k + a.length),
          ?_, ?_, fun e => ?_, fun f hf hf' => ?_⟩
        · rw [← List.append_assoc, hu]; exact hall
        · rw [List.length_append, List.length_take, List.length_drop, List.length_range']; omega
        · rw [List.mem_append]
          constructor
          · rintro ⟨d, h⟩
            rcases hports.1 h with h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
            exacts [absurd h.lt (lt_irrefl _), .inl h, .inr h]
          · rintro (h | h)
            exacts [⟨true, hports.2 (.inr ⟨rfl, .inl ⟨rfl, h⟩⟩)⟩, ⟨false, hports.2 (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩)⟩]
        · obtain ⟨s, hs, h⟩ := hf
          have h' := (hold hs).1 h
          rcases I.alive f (I.bound s f _ h') with h | ⟨r, hr⟩
          · simp only at h
            rw [← List.take_append_drop (k + a.length) u, ← hu, List.mem_append, List.mem_append] at h
            rcases h with (h | h) | h
            exacts [.inl h, .inr (.inl (List.mem_append_left _ h)), .inr (.inr h)]
          · exact absurd ((hold hr.lt).2 hr) (hf' r hr.lt) }

/-- **All layers.** -/
theorem OrderInv.run {w : Word} : ∀ {st : Word.State} {T : List ℕ} {cs : List Color},
    OrderInv st T → w.checkPlane = true → w.typeRun cs = some [] → cs.length = st.wires.length →
      OrderInv (w.run st) ((infos st w).foldl insertAfter T) ∧ (w.run st).wires = [] := by
  induction w with
  | nil =>
    intro st T cs I _ hT hl
    obtain rfl : cs = [] := Option.some.inj hT
    exact ⟨I, List.length_eq_zero_iff.1 hl.symm⟩
  | cons sl w ih =>
    intro st T cs I hP hT hl
    rw [Word.checkPlane, List.all_cons, Bool.and_eq_true] at hP
    rw [Word.typeRun, List.foldlM_cons] at hT
    obtain ⟨cs', h1, h2⟩ := Option.bind_eq_some_iff.1 hT
    obtain ⟨k, a, b, v, rfl, -, -⟩ := layer_facts hP.1
    simp only [Slice.typeRun, Option.ite_none_right_eq_some] at h1
    obtain ⟨⟨h1, -⟩, h3⟩ := h1
    obtain rfl := Option.some.inj h3
    refine ih (I.step hP.1 ?_) hP.2 h2 ?_
    · rintro k' a' b' vs' h
      obtain ⟨rfl, rfl, rfl, -⟩ := Slice.gen.inj h
      omega
    · obtain ⟨u, c, vs⟩ := st
      simp only at hl
      simp only [Slice.run, List.length_append, List.length_take, List.length_drop, List.length_ofFn]
      omega

/-- The order of the edges of a word. -/
theorem orderInv {w : Word} (hP : w.checkPlane = true) (hT : w.WellTyped [] []) :
    OrderInv (w.run ⟨[], 0, []⟩) (order w) ∧ (w.run ⟨[], 0, []⟩).wires = [] := by
  refine OrderInv.run (cs := []) ?_ hP hT rfl
  have h0 {t e d} : ¬ HasAt [] t e d := fun h => absurd h.lt (by simp)
  exact ⟨List.nodup_nil, by simp, .refl _, fun t e d h => (h0 h).elim, fun e h => absurd h (by simp),
    fun e h => absurd h (by simp), fun t e h => (h0 h).elim, fun t h => absurd h (by simp)⟩

end Doors.Tiles
