import Doors.Tiles.Basic

/-!
# Placements on a floor of tiles

A `World` is a list of doors that consists of ports and inner doors of tiles. A state is legal if
and only if every tile is legal (`legal_iff_local`), and a legal state exists if and only if one can
choose, for every port, the tile into which it opens, such that every tile can be completed
(`exists_legal_iff`).
-/

namespace Doors.Tiles

variable {F : Frame}

/-- The doors that belong to a tile: the ports that open into it, and the inner doors. -/
def owned (F : Frame) (P S : Side → Bool) (I : List Ax) : List Ax :=
  ([Side.left, .right, .bottom, .top].filter fun s => P s && S s).map F.port ++ I

theorem mem_owned {P S : Side → Bool} {I : List Ax} {d : Ax} :
    d ∈ owned F P S I ↔ d ∈ I ∨ ∃ s, P s = true ∧ S s = true ∧ d = F.port s := by
  have (s : Side) : s ∈ [Side.left, .right, .bottom, .top] := by cases s <;> simp
  simp only [owned, List.mem_append, List.mem_map, List.mem_filter, this, true_and,
    Bool.and_eq_true]
  constructor
  · rintro (⟨s, ⟨h1, h2⟩, rfl⟩ | h)
    · exact .inr ⟨s, h1, h2, rfl⟩
    · exact .inl h
  · rintro (h | ⟨s, h1, h2, rfl⟩)
    · exact .inr h
    · exact .inl ⟨s, ⟨h1, h2⟩, rfl⟩

/-- The doors `A` are the ports and inner doors of tiles. -/
structure World (F : Frame) (A : List Ax) (ports : ℕ × ℕ → Side → Bool) (inner : ℕ × ℕ → List Ax) :
    Prop where
  nodup : A.Nodup
  mem : ∀ d, d ∈ A ↔ ∃ p, (∃ e ∈ inner p, d = F.shift p e) ∨
    ∃ s, ports p s = true ∧ d = F.shift p (F.port s)
  /-- Neighbouring tiles agree on their common port. -/
  glue : ∀ p s q, Next p s q → ports p s = ports q s.opp
  /-- There is a tile on the other side of every port. -/
  next : ∀ p s, ports p s = true → ∃ q, Next p s q
  inner_ok : ∀ p, ∀ d ∈ inner p, innerTest F d = true

/-- The ports of the tile `p` that open into it. -/
def dirs (F : Frame) (o : Ax → Orientation) (p : ℕ × ℕ) (s : Side) : Bool :=
  decide ((o (F.shift p (F.port s))).side = s.inward)

theorem dirs_next {o : Ax → Orientation} {p q : ℕ × ℕ} {s : Side} (h : Next p s q) :
    dirs F o p s = !dirs F o q s.opp := by
  rw [dirs, dirs, ← shift_port h, Side.inward_opp]
  cases (o (F.shift p (F.port s))).side <;> cases s.inward <;> rfl

namespace World

variable {A : List Ax} {ports : ℕ × ℕ → Side → Bool} {inner : ℕ × ℕ → List Ax}

/-- Every door belongs to a tile. -/
theorem exists_owner (W : World F A ports inner) {d : Ax} (hd : d ∈ A) (o : Orientation) :
    ∃ p e, Owns F ports inner p e d o := by
  obtain ⟨p, ⟨e, he, rfl⟩ | ⟨s, hs, rfl⟩⟩ := (W.mem d).1 hd
  · exact ⟨p, e, rfl, .inl he⟩
  · by_cases h : o.side = s.inward
    · exact ⟨p, _, rfl, .inr ⟨s, hs, rfl, h⟩⟩
    · obtain ⟨q, hq⟩ := W.next p s hs
      refine ⟨q, F.port s.opp, shift_port hq, .inr ⟨s.opp, W.glue p s q hq ▸ hs, rfl, ?_⟩⟩
      rw [Side.inward_opp]
      revert h
      cases o.side <;> cases s.inward <;> simp

theorem mem_of_owned (W : World F A ports inner) {S : Side → Bool} {p : ℕ × ℕ} {e : Ax}
    (h : e ∈ owned F (ports p) S (inner p)) : F.shift p e ∈ A := by
  rcases mem_owned.1 h with h | ⟨s, hs, -, rfl⟩
  · exact (W.mem _).2 ⟨p, .inl ⟨e, h, rfl⟩⟩
  · exact (W.mem _).2 ⟨p, .inr ⟨s, hs, rfl⟩⟩

theorem mem_owned_of_owns {p : ℕ × ℕ} {e d : Ax} {o : Ax → Orientation}
    (h : Owns F ports inner p e d (o d)) : e ∈ owned F (ports p) (dirs F o p) (inner p) := by
  obtain ⟨rfl, h | ⟨s, hs, rfl, h⟩⟩ := h
  · exact mem_owned.2 (.inl h)
  · exact mem_owned.2 (.inr ⟨s, hs, by simpa [dirs] using h, rfl⟩)

/-- **A state is legal if and only if it is legal in every tile.** -/
theorem legal_iff_local (W : World F A ports inner) (o : Ax → Orientation) :
    LegalOn F.L A o ↔
      ∀ p, LegalOn F.L (owned F (ports p) (dirs F o p) (inner p)) (fun e => o (F.shift p e)) := by
  constructor
  · intro h p d hd e he hde
    have := h _ (W.mem_of_owned hd) _ (W.mem_of_owned he) fun h => hde (F.shift_injective p h)
    rwa [conflict_shift] at this
  · intro h d hd d' hd' hdd
    by_contra hc
    rw [Bool.not_eq_false] at hc
    obtain ⟨p, e, he⟩ := W.exists_owner hd (o d)
    obtain ⟨q, e', he'⟩ := W.exists_owner hd' (o d')
    rcases owns_separate W.inner_ok he he' hc with rfl | h'
    · have m := mem_owned_of_owns he
      have m' := mem_owned_of_owns he'
      obtain ⟨rfl, -⟩ := he
      obtain ⟨rfl, -⟩ := he'
      have := h p e m e' m' fun h => hdd (h ▸ rfl)
      rw [conflict_shift, this] at hc
      exact absurd hc (by simp)
    · exact hdd h'

end World

/-- A tile with ports `P` and inner doors `I` has a legal state in which exactly the ports in `S`
open into the tile. -/
def LocalOK (F : Frame) (P S : Side → Bool) (I : List Ax) : Prop :=
  ∃ w : Ax → Orientation, (∀ s, P s = true → S s = true → (w (F.port s)).side = s.inward) ∧
    LegalOn F.L (owned F P S I) w

/-- Put states of the tiles together. The tile of a door is found by division with remainder; a port
takes the state of the tile into which it opens. -/
def assemble (F : Frame) (S : ℕ × ℕ → Side → Bool) (w : ℕ × ℕ → Ax → Orientation) (d : Ax) :
    Orientation :=
  let p := (d.x / F.K, d.y / F.K)
  if d.vert = true ∧ d.x % F.K = 0 then
    if S p .left then w p (F.port .left) else w (p.1 - 1, p.2) (F.port .right)
  else if d.vert = false ∧ d.y % F.K = 0 then
    if S p .bottom then w p (F.port .bottom) else w (p.1, p.2 - 1) (F.port .top)
  else w p ⟨d.vert, d.x % F.K, d.y % F.K⟩

theorem inner_bounds {d : Ax} (h : innerTest F d = true) :
    (0 < d.x ∧ d.x < F.K) ∧ 0 < d.y ∧ d.y < F.K := by
  have h1 : boxTest F.L (d.quad F.L ⟨false, false⟩) 1 (F.K - 1) 1 (F.K - 1) = true := by
    simp only [innerTest, List.all_cons, Bool.and_eq_true] at h
    exact h.1.1
  obtain ⟨v, x, y⟩ := d
  cases v <;> simp [boxTest, Ax.quad] at h1 ⊢ <;> omega

theorem assemble_inner {S : ℕ × ℕ → Side → Bool} {w : ℕ × ℕ → Ax → Orientation} {p : ℕ × ℕ} {e : Ax}
    (h : innerTest F e = true) : assemble F S w (F.shift p e) = w p e := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := inner_bounds h
  have hK : 0 < F.K := h1.trans h2
  have a1 : (e.x + F.K * p.1) / F.K = p.1 := by
    rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt h2, zero_add]
  have a2 : (e.y + F.K * p.2) / F.K = p.2 := by
    rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt h4, zero_add]
  have b1 : (e.x + F.K * p.1) % F.K = e.x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  have b2 : (e.y + F.K * p.2) % F.K = e.y := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4]
  simp only [assemble, Frame.shift, a1, a2, b1, b2]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem assemble_port {S : ℕ × ℕ → Side → Bool} {w : ℕ × ℕ → Ax → Orientation} {p q : ℕ × ℕ}
    {s : Side} (hq : Next p s q) (h : S p s = true) (h' : S q s.opp = false) :
    assemble F S w (F.shift p (F.port s)) = w p (F.port s) := by
  have hL := F.hL; have ha := F.ha; have hK := F.hK
  have hK0 : 0 < F.K := by omega
  have haK : F.a < F.K := by omega
  have d1 (n : ℕ) : (F.a + F.K * n) / F.K = n := by
    rw [Nat.add_mul_div_left _ _ hK0, Nat.div_eq_of_lt haK, zero_add]
  have m1 (n : ℕ) : (F.a + F.K * n) % F.K = F.a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haK]
  have d2 (n : ℕ) : F.K * n / F.K = n := Nat.mul_div_cancel_left _ hK0
  have d3 (n : ℕ) : (F.K + F.K * n) / F.K = n + 1 := by
    rw [show F.K + F.K * n = F.K * (n + 1) by ring, d2]
  have m3 (n : ℕ) : (F.K + F.K * n) % F.K = 0 := by
    rw [show F.K + F.K * n = F.K * (n + 1) by ring, Nat.mul_mod_right]
  obtain ⟨x, y⟩ := p
  cases s <;> simp only [Next, Side.opp] at hq h'
  · simp [assemble, Frame.shift, Frame.port, d1, d2, h]
  · obtain rfl : q = (x + 1, y) := Prod.ext hq.1 hq.2.symm
    simp [assemble, Frame.shift, Frame.port, d1, d3, m3, h']
  · have : F.a ≠ 0 := ha.ne'
    simp [assemble, Frame.shift, Frame.port, d1, d2, h]
  · obtain rfl : q = (x, y + 1) := Prod.ext hq.2.symm hq.1
    simp [assemble, Frame.shift, Frame.port, d1, d3, m3, h']

namespace World

variable {A : List Ax} {ports : ℕ × ℕ → Side → Bool} {inner : ℕ × ℕ → List Ax}

/-- States of the tiles that fit together give a legal state of all doors, which agrees with them on
the doors that belong to the tiles. -/
theorem legal_assemble (W : World F A ports inner) {S : ℕ × ℕ → Side → Bool}
    {w : ℕ × ℕ → Ax → Orientation}
    (hS : ∀ p s q, Next p s q → ports p s = true → S p s = !S q s.opp)
    (hw : ∀ p s, ports p s = true → S p s = true → (w p (F.port s)).side = s.inward)
    (hl : ∀ p, LegalOn F.L (owned F (ports p) (S p) (inner p)) (w p)) :
    LegalOn F.L A (assemble F S w) ∧
      ∀ p s, ports p s = true → dirs F (assemble F S w) p s = S p s := by
  have hd : ∀ p s, ports p s = true → dirs F (assemble F S w) p s = S p s := by
    intro p s hs
    obtain ⟨q, hq⟩ := W.next p s hs
    have hpq := hS p s q hq hs
    cases h : S p s
    · rw [h] at hpq
      have hq' : S q s.opp = true := by revert hpq; cases S q s.opp <;> simp
      have hback : S p s.opp.opp = false := by cases s <;> exact h
      rw [dirs_next hq, dirs, assemble_port hq.symm hq' hback,
        hw q s.opp (W.glue p s q hq ▸ hs) hq']
      simp
    · rw [h] at hpq
      have hq' : S q s.opp = false := by revert hpq; cases S q s.opp <;> simp
      rw [dirs, assemble_port hq h hq', hw p s hs h]
      simp
  refine ⟨(W.legal_iff_local _).2 fun p => ?_, hd⟩
  have hdoor : ∀ d ∈ owned F (ports p) (S p) (inner p),
      assemble F S w (F.shift p d) = w p d := by
    intro d hd'
    rcases mem_owned.1 hd' with h | ⟨s, hs, h, rfl⟩
    · exact assemble_inner (W.inner_ok p d h)
    · obtain ⟨q, hq⟩ := W.next p s hs
      have hpq := hS p s q hq hs
      exact assemble_port hq h (by rw [h] at hpq; revert hpq; cases S q s.opp <;> simp)
  have hmem : ∀ d, d ∈ owned F (ports p) (dirs F (assemble F S w) p) (inner p) →
      d ∈ owned F (ports p) (S p) (inner p) := by
    intro d h
    rcases mem_owned.1 h with h1 | ⟨s, hs, h1, rfl⟩
    · exact mem_owned.2 (.inl h1)
    · exact mem_owned.2 (.inr ⟨s, hs, (hd p s hs).symm.trans h1, rfl⟩)
  intro d h e h' hde
  simp only [hdoor d (hmem d h), hdoor e (hmem e h')]
  exact hl p d (hmem d h) e (hmem e h') hde

/-- **A legal state exists if and only if the ports can be directed such that every tile can be
completed.** -/
theorem exists_legal_iff (W : World F A ports inner) :
    (∃ o, LegalOn F.L A o) ↔ ∃ S : ℕ × ℕ → Side → Bool,
      (∀ p s q, Next p s q → ports p s = true → S p s = !S q s.opp) ∧
        ∀ p, LocalOK F (ports p) (S p) (inner p) := by
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨dirs F o, fun p s q h _ => dirs_next h, fun p =>
      ⟨fun e => o (F.shift p e), fun s _ h => by simpa [dirs] using h, (W.legal_iff_local o).1 ho p⟩⟩
  · rintro ⟨S, hS, h⟩
    choose w hw hl using h
    exact ⟨_, (W.legal_assemble hS hw hl).1⟩

end World

end Doors.Tiles
