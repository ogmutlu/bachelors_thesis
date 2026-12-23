import Doors.Tiles.Build

/-!
# Moves of doors in a world of tiles

If every tile can rearrange its inner doors before a port door enters and after it leaves, then the
directions of the ports can be changed one by one by moving single doors.
-/

namespace Doors.Tiles

open Relation

/-! ### Moves of states -/

/-- At most one door changes, and both states are legal. -/
def GStep (L : ℕ) (A : List Ax) (o o' : Ax → Orientation) : Prop :=
  LegalOn L A o ∧ LegalOn L A o' ∧ ∃ d, ∀ e ∈ A, e ≠ d → o e = o' e

theorem reaches_of_gsteps {L : ℕ} (hL : 0 < L) {A : List Ax} (hA : A.Nodup) {o o' : Ax → Orientation}
    (h : ReflTransGen (GStep L A) o o') :
    Reaches (Legal .circular (A.map (Ax.toThreshold L))) (place L A o) (place L A o') := by
  induction h with
  | refl => exact .refl
  | @tail b c _ h ih =>
    obtain ⟨-, h2, d, h3⟩ := h
    by_cases hc : place L A b = place L A c
    · rwa [← hc]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      refine ih.tail ⟨(legal_place hL hA c).2 h2, i, hi, fun j hj => ?_⟩
      have key (k : Fin (A.map (Ax.toThreshold L)).length) (hk : place L A b k ≠ place L A c k) :
          A.get (k.cast (by simp)) = d := by
        by_contra hne
        exact hk (h3 _ (List.get_mem _ _) hne)
      by_contra hne
      have e := (key i hi).trans (key j hne).symm
      have := (List.Nodup.get_inj_iff hA).1 e
      exact hj (Fin.ext (by simpa using congrArg Fin.val this.symm))

theorem gsteps_of_reaches {L : ℕ} (hL : 0 < L) {A : List Ax} (hA : A.Nodup) {o : Ax → Orientation}
    (ho : LegalOn L A o) {p : Placement (A.map (Ax.toThreshold L))}
    (h : Reaches (Legal .circular (A.map (Ax.toThreshold L))) (place L A o) p) :
    ∃ o', place L A o' = p ∧ ReflTransGen (GStep L A) o o' := by
  induction h with
  | refl => exact ⟨o, rfl, .refl⟩
  | @tail b c hb h ih =>
    obtain ⟨o₁, rfl, h1⟩ := ih
    obtain ⟨o₂, rfl⟩ := place_surjective hA c
    obtain ⟨h2, i, -, h3⟩ := h
    have hl : LegalOn L A o₁ := (legal_place hL hA _).1 (Reaches.legal hb ((legal_place hL hA _).2 ho))
    refine ⟨o₂, rfl, h1.tail ⟨hl, (legal_place hL hA _).1 h2, A.get (i.cast (by simp)), ?_⟩⟩
    intro e he hne
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have := h3 ⟨j, by simpa using hj⟩ (by rintro rfl; exact hne rfl)
    simpa [place] using this

/-! ### States of a tile -/

/-- The doors that belong to a tile are placed legally, and its ports open into the tile. -/
def TileOK (F : Frame) (P S : Side → Bool) (I : List Ax) (w : Ax → Orientation) : Prop :=
  (∀ s, P s = true → S s = true → (w (F.port s)).side = s.inward) ∧ LegalOn F.L (owned F P S I) w

/-- At most one door of the tile changes. -/
def LStep (F : Frame) (P S : Side → Bool) (I : List Ax) (w w' : Ax → Orientation) : Prop :=
  TileOK F P S I w ∧ TileOK F P S I w' ∧ ∃ d, ∀ e ∈ owned F P S I, e ≠ d → w e = w' e

theorem TileOK.mono {F : Frame} {P S S' : Side → Bool} {I : List Ax} {w : Ax → Orientation}
    (hS : ∀ s, P s = true → S s = true → S' s = true) (h : TileOK F P S' I w) : TileOK F P S I w := by
  have hm : ∀ d ∈ owned F P S I, d ∈ owned F P S' I := by
    intro d hd
    rcases mem_owned.1 hd with h | ⟨s, h1, h2, rfl⟩
    exacts [mem_owned.2 (.inl h), mem_owned.2 (.inr ⟨s, h1, hS s h1 h2, rfl⟩)]
  exact ⟨fun s h1 h2 => h.1 s h1 (hS s h1 h2), fun d hd e he => h.2 d (hm d hd) e (hm e he)⟩

theorem GStep.symm {L : ℕ} {A : List Ax} {o o' : Ax → Orientation} (h : GStep L A o o') :
    GStep L A o' o :=
  let ⟨h1, h2, d, h3⟩ := h
  ⟨h2, h1, d, fun e he hne => (h3 e he hne).symm⟩

theorem LStep.symm {F : Frame} {P S : Side → Bool} {I : List Ax} {w w' : Ax → Orientation}
    (h : LStep F P S I w w') : LStep F P S I w' w :=
  let ⟨h1, h2, d, h3⟩ := h
  ⟨h2, h1, d, fun e he hne => (h3 e he hne).symm⟩

theorem rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : ReflTransGen r a b) : ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (hr _ _ h) ih

namespace World

variable {F : Frame} {A : List Ax} {ports : ℕ × ℕ → Side → Bool} {inner : ℕ × ℕ → List Ax}

/-- The ports on both sides of a border agree. -/
def Consistent (ports S : ℕ × ℕ → Side → Bool) : Prop :=
  ∀ p s q, Next p s q → ports p s = true → S p s = !S q s.opp

/-- Every door belongs to a tile, from which it takes its state. -/
theorem owner (W : World F A ports inner) {S : ℕ × ℕ → Side → Bool} (hS : Consistent ports S) {a : Ax}
    (ha : a ∈ A) : ∃ p e, a = F.shift p e ∧ (∀ w, assemble F S w a = w p e) ∧
      (e ∈ inner p ∨ ∃ s, ports p s = true ∧ S p s = true ∧ e = F.port s) := by
  have port {p q : ℕ × ℕ} {s : Side} (hq : Next p s q) (hs : ports p s = true) (h : S p s = true) (w) :
      assemble F S w (F.shift p (F.port s)) = w p (F.port s) := by
    refine assemble_port hq h ?_
    have := hS p s q hq hs
    rw [h] at this; revert this; cases S q s.opp <;> simp
  obtain ⟨p, ⟨e, he, rfl⟩ | ⟨s, hs, rfl⟩⟩ := (W.mem a).1 ha
  · exact ⟨p, e, rfl, fun w => assemble_inner (W.inner_ok p e he), .inl he⟩
  · obtain ⟨q, hq⟩ := W.next p s hs
    cases h : S p s
    · have h' : S q s.opp = true := by
        have := hS p s q hq hs
        rw [h] at this; revert this; cases S q s.opp <;> simp
      have hs' : ports q s.opp = true := W.glue p s q hq ▸ hs
      refine ⟨q, F.port s.opp, shift_port hq, fun w => ?_, .inr ⟨_, hs', h', rfl⟩⟩
      rw [shift_port hq]; exact port hq.symm hs' h' w
    · exact ⟨p, F.port s, rfl, port hq hs h, .inr ⟨s, hs, h, rfl⟩⟩

/-- A change of one door inside a tile is a move. -/
theorem gstep_lift (W : World F A ports inner) {S : ℕ × ℕ → Side → Bool} (hS : Consistent ports S)
    {w : ℕ × ℕ → Ax → Orientation} (hw : ∀ p, TileOK F (ports p) (S p) (inner p) (w p)) {r : ℕ × ℕ}
    {v : Ax → Orientation} (h : ReflTransGen (LStep F (ports r) (S r) (inner r)) (w r) v) :
    ReflTransGen (GStep F.L A) (assemble F S w) (assemble F S (Function.update w r v)) := by
  induction h with
  | refl => rw [Function.update_eq_self]
  | @tail b c _ h ih =>
    refine ih.tail ?_
    obtain ⟨h1, h2, d, h3⟩ := h
    have ok {b : Ax → Orientation} (h : TileOK F (ports r) (S r) (inner r) b) (p : ℕ × ℕ) :
        TileOK F (ports p) (S p) (inner p) (Function.update w r b p) := by
      by_cases hp : p = r
      · subst hp; rwa [Function.update_self]
      · rw [Function.update_of_ne hp]; exact hw p
    refine ⟨(W.legal_assemble hS (fun p => (ok h1 p).1) fun p => (ok h1 p).2).1,
      (W.legal_assemble hS (fun p => (ok h2 p).1) fun p => (ok h2 p).2).1, F.shift r d, ?_⟩
    intro a ha hne
    obtain ⟨p, e, rfl, he, hm⟩ := W.owner hS ha
    rw [he, he]
    by_cases hp : p = r
    · subst hp
      rw [Function.update_self, Function.update_self]
      exact h3 e (mem_owned.2 hm) fun h => hne (h ▸ rfl)
    · rw [Function.update_of_ne hp, Function.update_of_ne hp]

/-- Turning one port door around is a move. -/
theorem gstep_flip (W : World F A ports inner) {S S' : ℕ × ℕ → Side → Bool} (hS : Consistent ports S)
    (hS' : Consistent ports S') {p q : ℕ × ℕ} {s : Side} (hq : Next p s q) (hs : ports p s = true)
    (h1 : S p s = true)
    (he : ∀ r t, (r, t) ≠ (p, s) → (r, t) ≠ (q, s.opp) → ports r t = true → S r t = S' r t)
    {w : ℕ × ℕ → Ax → Orientation} (hw : ∀ p, TileOK F (ports p) (S p) (inner p) (w p))
    (hw' : ∀ p, TileOK F (ports p) (S' p) (inner p) (w p)) :
    GStep F.L A (assemble F S w) (assemble F S' w) := by
  refine ⟨(W.legal_assemble hS (fun p => (hw p).1) fun p => (hw p).2).1,
    (W.legal_assemble hS' (fun p => (hw' p).1) fun p => (hw' p).2).1, F.shift p (F.port s), ?_⟩
  intro a ha hne
  obtain ⟨r, e, rfl, hv, hm⟩ := W.owner hS ha
  rw [hv]
  rcases hm with hm | ⟨t, ht, ht', rfl⟩
  · exact (assemble_inner (W.inner_ok r e hm)).symm
  · obtain ⟨x, hx⟩ := W.next r t ht
    have h2 : S' r t = true := by
      rw [← he r t ?_ ?_ ht]; · exact ht'
      · rintro h; cases h; exact hne rfl
      · rintro h; cases h
        have := hS p s q hq hs
        rw [h1, ht'] at this; exact absurd this (by decide)
    refine (assemble_port hx h2 ?_).symm
    have := hS' r t x hx ht
    rw [h2] at this; revert this; cases S' x t.opp <;> simp

end World

/-! ### Tiles with resting states -/

/-- The ports in `S`, as four values. -/
def Key.mask (k : Key) (S : Side → Bool) : Four := Four.of fun s => k.ports s && S s

/-- The four values without the side `s`. -/
def Four.erase (f : Four) (s : Side) : Four := Four.of fun t => f.get t && !decide (t = s)

/-- Tiles with a resting state for every allowed set of ports. When a port door leaves, the other
doors can move to the new resting state one by one. -/
structure MovingTiles extends TileSet where
  /-- The resting states. -/
  rest : Key → Four → Ax → Orientation
  rest_ok : ∀ k, good k = true → ∀ S : Four, k.allowed S.get = true →
    (∀ t, S.get t = true → k.ports t = true) → TileOK F k.ports S.get (inner k) (rest k S)
  rest_move : ∀ k, good k = true → ∀ (S : Four) (s : Side), k.allowed S.get = true → k.ports s = true →
    S.get s = true → (∀ t, S.get t = true → k.ports t = true) →
      ReflTransGen (LStep F k.ports (S.erase s).get (inner k)) (rest k (S.erase s)) (rest k S)

theorem Key.allowed_congr (k : Key) {S S' : Side → Bool} (h : ∀ s, k.ports s = true → S s = S' s) :
    k.allowed S = k.allowed S' := by
  have h1 (s : Side) : (k.2.1.get s && !S s) = (k.2.1.get s && !S' s) := by
    cases hs : k.2.1.get s
    · simp
    · rw [h s (by simp [Key.ports, hs])]
  have h2 (s : Side) : (k.2.1.get s && S s) = (k.2.1.get s && S' s) := by
    cases hs : k.2.1.get s
    · simp
    · rw [h s (by simp [Key.ports, hs])]
  have h3 (s : Side) : (k.2.2.get s && S s) = (k.2.2.get s && S' s) := by
    cases hs : k.2.2.get s
    · simp
    · rw [h s (by simp [Key.ports, hs])]
  simp only [Key.allowed, h1, h2, h3]

theorem Key.mask_get (k : Key) (S : Side → Bool) (s : Side) :
    (k.mask S).get s = (k.ports s && S s) := by simp [Key.mask]

theorem Key.allowed_mask (k : Key) (S : Side → Bool) : k.allowed (k.mask S).get = k.allowed S :=
  k.allowed_congr fun s hs => by simp [Key.mask_get, hs]

/-- Opening fewer ports into the tile is always allowed. -/
theorem Key.allowed_mono (k : Key) {S S' : Side → Bool}
    (h : ∀ s, k.ports s = true → S s = true → S' s = true) (h' : k.allowed S' = true) :
    k.allowed S = true := by
  unfold Key.allowed at h' ⊢
  split
  · rename_i hk
    rw [ite_eq_left hk, List.any_eq_true] at h'
    obtain ⟨s, hs, h1⟩ := h'
    refine List.any_eq_true.2 ⟨s, hs, ?_⟩
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    by_contra hc
    have := h s (by simp [Key.ports, h1.1]) (by simpa using hc)
    rw [h1.2] at this; exact absurd this (by decide)
  · rename_i hk
    rw [ite_eq_right hk, Bool.not_eq_true', Bool.and_eq_false_iff] at h'
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    have key (f : Four) (hf : ∀ s, f.get s = true → k.ports s = true)
        (h1 : (sides.any fun s => f.get s && S' s) = false) :
        (sides.any fun s => f.get s && S s) = false := by
      rw [List.any_eq_false] at h1 ⊢
      intro s hs hc
      rw [Bool.and_eq_true] at hc
      exact h1 s hs (by rw [hc.1, h s (hf s hc.1) hc.2]; rfl)
    exact h'.imp (key _ fun s hs => by simp [Key.ports, hs]) (key _ fun s hs => by simp [Key.ports, hs])

section Rest

variable {ℳ : MovingTiles} {E : List Seg} {N T : List (ℕ × ℕ)}

theorem tileOK_mask {F : Frame} {k : Key} {S : Side → Bool} {I : List Ax} {w : Ax → Orientation} :
    TileOK F k.ports (k.mask S).get I w ↔ TileOK F k.ports S I w :=
  ⟨TileOK.mono fun s h1 h2 => by simp [Key.mask_get, h1, h2],
    TileOK.mono fun s h1 h2 => by simpa [Key.mask_get, h1] using h2⟩

variable (ℳ E N) in
/-- All tiles are in their resting states. -/
def restAt (S : ℕ × ℕ → Side → Bool) (p : ℕ × ℕ) : Ax → Orientation :=
  ℳ.rest (tileKey E N p) ((tileKey E N p).mask (S p))

variable (ℳ E N) in
/-- The state of all doors in which every tile is in its resting state. -/
def resting (S : ℕ × ℕ → Side → Bool) : Ax → Orientation := assemble ℳ.F S (restAt ℳ E N S)

/-- The directions of the ports are consistent and allowed by all tiles. -/
structure Allowed (E : List Seg) (N : List (ℕ × ℕ)) (S : ℕ × ℕ → Side → Bool) : Prop where
  consistent : World.Consistent (fun p => (tileKey E N p).ports) S
  allowed : ∀ p, (tileKey E N p).allowed (S p) = true

theorem restAt_ok (h : SegsOK ℳ.toTileSet E N T) {S : ℕ × ℕ → Side → Bool} (hS : Allowed E N S)
    (p : ℕ × ℕ) : TileOK ℳ.F (tileKey E N p).ports (S p) (ℳ.inner (tileKey E N p)) (restAt ℳ E N S p) :=
  tileOK_mask.1 (ℳ.rest_ok _ (h.small p) _ (by rw [Key.allowed_mask]; exact hS.allowed p)
    fun x hx => by rw [Key.mask_get, Bool.and_eq_true] at hx; exact hx.1)

theorem legal_resting (h : SegsOK ℳ.toTileSet E N T) {S : ℕ × ℕ → Side → Bool} (hS : Allowed E N S) :
    LegalOn ℳ.F.L (doorsOf ℳ.toTileSet E N T) (resting ℳ E N S) :=
  ((world h).legal_assemble hS.consistent (fun p => (restAt_ok h hS p).1) fun p =>
    (restAt_ok h hS p).2).1

/-- **One port door can be turned around by moving single doors.** -/
theorem resting_flip (h : SegsOK ℳ.toTileSet E N T) {S S' : ℕ × ℕ → Side → Bool} (hS : Allowed E N S)
    (hS' : Allowed E N S') {p q : ℕ × ℕ} {s : Side} (hq : Next p s q)
    (hs : (tileKey E N p).ports s = true) (h1 : S p s = true) (h1' : S' p s = false)
    (he : ∀ r t, (r, t) ≠ (p, s) → (r, t) ≠ (q, s.opp) → (tileKey E N r).ports t = true →
      S r t = S' r t) :
    ReflTransGen (GStep ℳ.F.L (doorsOf ℳ.toTileSet E N T)) (resting ℳ E N S) (resting ℳ E N S') := by
  have W := world h
  have hpq : p ≠ q := by rintro rfl; cases s <;> simp only [Next] at hq <;> omega
  have hsq : (tileKey E N q).ports s.opp = true := by rw [← W.glue p s q hq]; exact hs
  have h2 : S q s.opp = false := by
    have := hS.consistent p s q hq hs
    rw [h1] at this; revert this; cases S q s.opp <;> simp
  have h2' : S' q s.opp = true := by
    have := hS'.consistent p s q hq hs
    rw [h1'] at this; revert this; cases S' q s.opp <;> simp
  -- the resting states of a tile before and after the port `t` opens into it
  have key {S S' : ℕ × ℕ → Side → Bool} (hS' : Allowed E N S') {r : ℕ × ℕ} {t : Side}
      (ht : (tileKey E N r).ports t = true) (h1 : S r t = false) (h2 : S' r t = true)
      (he : ∀ x, x ≠ t → (tileKey E N r).ports x = true → S r x = S' r x) :
      ReflTransGen (LStep ℳ.F (tileKey E N r).ports (S r) (ℳ.inner (tileKey E N r)))
        (restAt ℳ E N S r) (restAt ℳ E N S' r) := by
    have e : ((tileKey E N r).mask (S' r)).erase t = (tileKey E N r).mask (S r) := by
      unfold Four.erase Key.mask
      congr 1; funext x
      rw [Four.get_of]
      by_cases hx : x = t
      · subst hx; simp [h1]
      · cases hp : (tileKey E N r).ports x
        · simp
        · simp [hx, he x hx hp]
    have := ℳ.rest_move _ (h.small r) ((tileKey E N r).mask (S' r)) t
      (by rw [Key.allowed_mask]; exact hS'.allowed r) ht (by simp [Key.mask_get, ht, h2])
      (fun x hx => by rw [Key.mask_get, Bool.and_eq_true] at hx; exact hx.1)
    rw [e] at this
    refine ReflTransGen.mono (fun a b hab => ?_) _ _ this
    exact ⟨tileOK_mask.1 hab.1, tileOK_mask.1 hab.2.1, hab.2.2.imp fun d hd x hx => hd x (by
      rcases mem_owned.1 hx with h | ⟨s, h1, h2, rfl⟩
      exacts [mem_owned.2 (.inl h), mem_owned.2 (.inr ⟨s, h1, by simp [Key.mask_get, h1, h2], rfl⟩)])⟩
  -- first the tile `q` makes room
  have a1 := W.gstep_lift hS.consistent (restAt_ok h hS) (r := q) (key hS' hsq h2 h2' fun x hx hp =>
    he q x (fun h => hpq (Prod.ext_iff.1 h).1.symm) (fun h => hx (Prod.ext_iff.1 h).2) hp)
  set w₁ := Function.update (restAt ℳ E N S) q (restAt ℳ E N S' q) with hw₁
  -- the states of the other tiles do not change
  have hr (r : ℕ × ℕ) (h1 : r ≠ p) (h2 : r ≠ q) : restAt ℳ E N S' r = restAt ℳ E N S r := by
    unfold restAt Key.mask
    congr 2; funext x
    cases hp : (tileKey E N r).ports x
    · rfl
    · rw [he r x (fun h => h1 (Prod.ext_iff.1 h).1) (fun h => h2 (Prod.ext_iff.1 h).1) hp]
  have hsub : ∀ x, (tileKey E N p).ports x = true → S' p x = true → S p x = true := by
    intro x hp hx
    by_cases hxs : x = s
    · subst hxs; exact h1
    · rw [he p x (fun h => hxs (Prod.ext_iff.1 h).2) (fun h => hpq (Prod.ext_iff.1 h).1) hp]; exact hx
  have hsub' : ∀ x, (tileKey E N q).ports x = true → S q x = true → S' q x = true := by
    intro x hp hx
    by_cases hxs : x = s.opp
    · subst hxs; exact h2'
    · rw [← he q x (fun h => hpq (Prod.ext_iff.1 h).1.symm) (fun h => hxs (Prod.ext_iff.1 h).2) hp]; exact hx
  have ok1 : ∀ r, TileOK ℳ.F (tileKey E N r).ports (S r) (ℳ.inner (tileKey E N r)) (w₁ r) := by
    intro r
    by_cases hrq : r = q
    · subst hrq; rw [hw₁, Function.update_self]; exact (restAt_ok h hS' r).mono hsub'
    · rw [hw₁, Function.update_of_ne hrq]; exact restAt_ok h hS r
  have ok2 : ∀ r, TileOK ℳ.F (tileKey E N r).ports (S' r) (ℳ.inner (tileKey E N r)) (w₁ r) := by
    intro r
    by_cases hrq : r = q
    · subst hrq; rw [hw₁, Function.update_self]; exact restAt_ok h hS' r
    · rw [hw₁, Function.update_of_ne hrq]
      by_cases hrp : r = p
      · subst hrp; exact (restAt_ok h hS r).mono hsub
      · rw [← hr r hrp hrq]; exact restAt_ok h hS' r
  have a2 := W.gstep_flip hS.consistent hS'.consistent hq hs h1 he ok1 ok2
  -- at last the tile `p` moves to its new resting state
  have a3 := W.gstep_lift hS'.consistent ok2 (r := p) (v := restAt ℳ E N S' p) (by
    rw [hw₁, Function.update_of_ne hpq]
    refine rtg_symm (fun _ _ h => LStep.symm h) (key hS hs h1' h1 fun x hx hp => ?_)
    exact (he p x (fun h => hx (Prod.ext_iff.1 h).2) (fun h => hpq (Prod.ext_iff.1 h).1) hp).symm)
  have e : Function.update w₁ p (restAt ℳ E N S' p) = restAt ℳ E N S' := by
    funext r
    by_cases hrp : r = p
    · subst hrp; rw [Function.update_self]
    · rw [Function.update_of_ne hrp, hw₁]
      by_cases hrq : r = q
      · subst hrq; rw [Function.update_self]
      · rw [Function.update_of_ne hrq, hr r hrp hrq]
  rw [e] at a3
  exact (a1.tail a2).trans a3

end Rest

end Doors.Tiles
