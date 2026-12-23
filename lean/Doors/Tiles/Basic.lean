import Doors.Tiles.Quad
import Doors.Problems

/-!
# Tiles of doors

The plane is divided into square tiles of side `K`. All doors have length `L` and are horizontal or
vertical. A *port* is a door in the middle of a common side of two tiles; the other doors lie inside
a tile. A port door opens into one of its two tiles, and it can only interfere with doors of that
tile. So a placement is legal if and only if it is legal in every tile (`legal_iff_local`).
-/

namespace Doors.Tiles

/-- A vertical or horizontal door threshold of a fixed length, given by its lower or left end. -/
structure Ax where
  /-- Vertical or horizontal. -/
  vert : Bool
  /-- The lower or left end. -/
  x : ℕ
  /-- The lower or left end. -/
  y : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The threshold with length `L`. -/
def Ax.toThreshold (L : ℕ) (d : Ax) : Threshold :=
  if d.vert then ⟨(d.x, d.y), (d.x, d.y + L)⟩ else ⟨(d.x, d.y), (d.x + L, d.y)⟩

/-- The quarter disk of a door. -/
def Ax.quad (L : ℕ) (d : Ax) (o : Orientation) : Quad :=
  if d.vert then ⟨d.x, if o.hinge then d.y + L else d.y, !o.side, !o.hinge⟩
  else ⟨if o.hinge then d.x + L else d.x, d.y, !o.hinge, o.side⟩

theorem Ax.toThreshold_ne {L : ℕ} (hL : 0 < L) (d : Ax) :
    (d.toThreshold L).a ≠ (d.toThreshold L).b := by
  obtain ⟨v, x, y⟩ := d
  cases v <;> simp [Ax.toThreshold] <;> omega

theorem Ax.toThreshold_injective {L : ℕ} (hL : 0 < L) : Function.Injective (Ax.toThreshold L) := by
  rintro ⟨v, x, y⟩ ⟨v', x', y'⟩ h
  cases v <;> cases v' <;> simp [Ax.toThreshold] at h ⊢ <;> omega

theorem Ax.axis {L : ℕ} (d : Ax) : (d.toThreshold L).IsAxisParallel L := by
  obtain ⟨v, x, y⟩ := d
  cases v <;> simp [Ax.toThreshold, Threshold.IsAxisParallel]

theorem Ax.mem_region {L : ℕ} (hL : 0 < L) (d : Ax) (o : Orientation) (v : Plane) :
    v ∈ doorRegion .circular (d.toThreshold L) o ↔ (d.quad L o).Mem L v := by
  rw [mem_doorRegion_iff (d.toThreshold_ne hL)]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨w, x, y⟩ := d
  obtain ⟨s, h⟩ := o
  have m (z : ℝ) : 0 ≤ z * L ↔ 0 ≤ z := mul_nonneg_iff_of_pos_right hL'
  have m' (z : ℝ) : 0 ≤ -(z * L) ↔ z ≤ 0 := by rw [← neg_mul, m, neg_nonneg]
  cases w <;> cases s <;> cases h <;>
    simp [Ax.toThreshold, Ax.quad, toQuarter, Quarter.Mem, Quad.Mem, rdot, dot, vecAlong, vecAcross,
      m, m', sq] <;> tauto

/-- Interference of two doors by the fast test. -/
def Ax.conflict (L : ℕ) (d : Ax) (o : Orientation) (e : Ax) (o' : Orientation) : Bool :=
  quadConflict L (d.quad L o) (e.quad L o')

theorem Ax.conflict_iff {L : ℕ} (hL : 0 < L) (d e : Ax) (o o' : Orientation) :
    d.conflict L o e o' = true ↔
      Interferes .circular (d.toThreshold L) o (e.toThreshold L) o' := by
  rw [Ax.conflict, quadConflict_iff]
  simp only [← Ax.mem_region hL]
  rfl

theorem Ax.conflict_comm {L : ℕ} (hL : 0 < L) (d e : Ax) (o o' : Orientation) :
    d.conflict L o e o' = e.conflict L o' d o := by
  rw [Bool.eq_iff_iff, Ax.conflict_iff hL, Ax.conflict_iff hL, interferes_comm]

/-! ### Legal states of a list of doors -/

/-- No two different doors of the list interfere. The states are functions on all doors. -/
def LegalOn (L : ℕ) (A : List Ax) (o : Ax → Orientation) : Prop :=
  ∀ d ∈ A, ∀ e ∈ A, d ≠ e → d.conflict L (o d) e (o e) = false

/-- The placement given by a state. -/
def place (L : ℕ) (A : List Ax) (o : Ax → Orientation) : Placement (A.map (Ax.toThreshold L)) :=
  fun i => o (A.get (i.cast (by simp)))

theorem legal_place {L : ℕ} (hL : 0 < L) {A : List Ax} (hA : A.Nodup) (o : Ax → Orientation) :
    Legal .circular (A.map (Ax.toThreshold L)) (place L A o) ↔ LegalOn L A o := by
  constructor
  · intro h d hd e he hde
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have := h ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (fun hij => hde (by
      have : i = j := by simpa using hij
      subst this; rfl))
    rw [← Bool.not_eq_true, Ax.conflict_iff hL]
    simpa [place] using this
  · intro h i j hij
    have hi : (i : ℕ) < A.length := by simpa using i.2
    have hj : (j : ℕ) < A.length := by simpa using j.2
    have := h A[i] (List.getElem_mem hi) A[j] (List.getElem_mem hj) fun e =>
      hij (Fin.ext ((List.Nodup.getElem_inj_iff hA).1 e))
    rw [← Bool.not_eq_true, Ax.conflict_iff hL] at this
    simpa [place] using this

theorem place_surjective {L : ℕ} {A : List Ax} (hA : A.Nodup) :
    Function.Surjective (place L A) := by
  intro p
  refine ⟨fun d => if h : A.idxOf d < A.length then p ⟨A.idxOf d, by simpa using h⟩ else default, ?_⟩
  funext i
  have hi : (i : ℕ) < A.length := by simpa using i.2
  simp [place, hA.idxOf_getElem, hi]

theorem valid_map {L : ℕ} (hL : 0 < L) {A : List Ax} (hA : A.Nodup) :
    ValidThresholds (A.map (Ax.toThreshold L)) := by
  refine ⟨fun d hd => ?_, hA.map (Ax.toThreshold_injective hL)⟩
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd
  exact e.toThreshold_ne hL

theorem mem_doorPlacement_iff {L : ℕ} (hL : 0 < L) {A : List Ax} (hA : A.Nodup) :
    A.map (Ax.toThreshold L) ∈ DoorPlacement ↔ ∃ o, LegalOn L A o := by
  refine (and_iff_right (valid_map hL hA)).trans ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨o, rfl⟩ := place_surjective hA p
    exact ⟨o, (legal_place hL hA o).1 hp⟩
  · rintro ⟨o, ho⟩
    exact ⟨_, (legal_place hL hA o).2 ho⟩

/-! ### Tiles and ports -/

/-- The four sides of a tile. -/
inductive Side
  | left | right | bottom | top
  deriving DecidableEq, Repr, Fintype

/-- The opposite side. -/
def Side.opp : Side → Side
  | .left => .right | .right => .left | .bottom => .top | .top => .bottom

/-- `Next p s q`: the tile `q` lies next to `p` at the side `s`. -/
def Next (p : ℕ × ℕ) (s : Side) (q : ℕ × ℕ) : Prop :=
  match s with
  | .left => p.1 = q.1 + 1 ∧ p.2 = q.2
  | .right => q.1 = p.1 + 1 ∧ p.2 = q.2
  | .bottom => p.2 = q.2 + 1 ∧ p.1 = q.1
  | .top => q.2 = p.2 + 1 ∧ p.1 = q.1

theorem Next.symm {p q : ℕ × ℕ} {s : Side} (h : Next p s q) : Next q s.opp p := by
  cases s <;> simp only [Next, Side.opp] at h ⊢ <;> omega

theorem Next.unique {p q q' : ℕ × ℕ} {s : Side} (h : Next p s q) (h' : Next p s q') : q = q' := by
  cases s <;> simp only [Next] at h h' <;> ext <;> omega

/-- The side to which a port door at the side `s` opens if it opens into the tile. -/
def Side.inward : Side → Bool
  | .left => false | .right => true | .bottom => true | .top => false

theorem Side.inward_opp (s : Side) : s.opp.inward = !s.inward := by cases s <;> rfl

/-- The measures of a tile: door length `L`, side length `K`, and ports from `a` to `a + L`. -/
structure Frame where
  /-- The length of the doors. -/
  L : ℕ
  /-- The side length of a tile. -/
  K : ℕ
  /-- Where the ports start. -/
  a : ℕ
  hL : 0 < L
  ha : 0 < a
  hK : a + L < K

variable (F : Frame)

/-- The port at a side of the tile at the origin. -/
def Frame.port : Side → Ax
  | .left => ⟨true, 0, F.a⟩ | .right => ⟨true, F.K, F.a⟩
  | .bottom => ⟨false, F.a, 0⟩ | .top => ⟨false, F.a, F.K⟩

/-- Move a door into the tile `p`. -/
def Frame.shift (p : ℕ × ℕ) (d : Ax) : Ax := ⟨d.vert, d.x + F.K * p.1, d.y + F.K * p.2⟩

variable {F}

theorem Frame.shift_injective (p : ℕ × ℕ) : Function.Injective (F.shift p) := by
  rintro ⟨v, x, y⟩ ⟨v', x', y'⟩ h
  simpa [Frame.shift] using h

theorem conflict_shift (p : ℕ × ℕ) (d e : Ax) (o o' : Orientation) :
    (F.shift p d).conflict F.L o (F.shift p e) o' = d.conflict F.L o e o' := by
  obtain ⟨v, x, y⟩ := d
  obtain ⟨v', x', y'⟩ := e
  have e1 (z w c : ℤ) : (z + c) - (w + c) = z - w := by ring
  have e2 (z w c : ℤ) : (z + c + F.L) - (w + c) = z + F.L - w := by ring
  have e3 (z w c : ℤ) : (z + c) - (w + c + F.L) = z - (w + F.L) := by ring
  simp only [Ax.conflict, quadConflict, Ax.quad, Frame.shift, Nat.cast_add]
  cases v <;> cases v' <;> cases o.hinge <;> cases o'.hinge <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, e1, e2, e3]

/-- A port belongs to two tiles. -/
theorem shift_port {p q : ℕ × ℕ} {s : Side} (h : Next p s q) :
    F.shift p (F.port s) = F.shift q (F.port s.opp) := by
  cases s <;> simp only [Next] at h <;> obtain ⟨h1, h2⟩ := h <;>
    simp only [Frame.shift, Frame.port, Side.opp, Ax.mk.injEq, true_and, h1, h2] <;>
    first | (refine ⟨?_, ?_⟩ <;> first | trivial | ring) | ring

/-- The area of a door lies in the rectangle `[x₀, x₁] × [y₀, y₁]`. -/
def InBox (F : Frame) (d : Ax) (o : Orientation) (x₀ x₁ y₀ y₁ : ℤ) : Prop :=
  ∀ v, (d.quad F.L o).Mem F.L v → ((x₀ : ℝ) ≤ v.1 ∧ v.1 ≤ x₁) ∧ (y₀ : ℝ) ≤ v.2 ∧ v.2 ≤ y₁

/-- The rectangle spanned by the two legs, as a test. -/
def boxTest (L : ℕ) (q : Quad) (x₀ x₁ y₀ y₁ : ℤ) : Bool :=
  decide (x₀ ≤ if q.right then q.x else q.x - L) && decide ((if q.right then q.x + L else q.x) ≤ x₁) &&
    decide (y₀ ≤ if q.up then q.y else q.y - L) && decide ((if q.up then q.y + L else q.y) ≤ y₁)

theorem inBox_of_test {d : Ax} {o : Orientation} {x₀ x₁ y₀ y₁ : ℤ}
    (h : boxTest F.L (d.quad F.L o) x₀ x₁ y₀ y₁ = true) : InBox F d o x₀ x₁ y₀ y₁ := by
  intro v hv
  generalize d.quad F.L o = q at h hv
  obtain ⟨x, y, r, u⟩ := q
  obtain ⟨X, Y⟩ := v
  obtain ⟨h1, h2, h3⟩ := hv
  have hL : (0 : ℝ) ≤ F.L := Nat.cast_nonneg _
  have b1 := abs_le_of_sq_le_sq' (show (X - x) ^ 2 ≤ (F.L : ℝ) ^ 2 by nlinarith [sq_nonneg (Y - y)]) hL
  have b2 := abs_le_of_sq_le_sq' (show (Y - y) ^ 2 ≤ (F.L : ℝ) ^ 2 by nlinarith [sq_nonneg (X - x)]) hL
  simp only [boxTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h
  have h4 := (Int.cast_le (R := ℝ)).2 h4
  have h5 := (Int.cast_le (R := ℝ)).2 h5
  have h6 := (Int.cast_le (R := ℝ)).2 h6
  have h7 := (Int.cast_le (R := ℝ)).2 h7
  cases r <;> cases u <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, sub_nonneg] at h1 h2 h4 h5 h6 h7 ⊢ <;>
    push_cast at h4 h5 h6 h7 <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### Doors of different tiles -/

/-- `Owns ports inner p e d o`: the door `d` with orientation `o` belongs to the tile `p`, where it is
the door `e` moved from the origin. A port belongs to the tile into which it opens. -/
def Owns (F : Frame) (ports : ℕ × ℕ → Side → Bool) (inner : ℕ × ℕ → List Ax) (p : ℕ × ℕ) (e d : Ax)
    (o : Orientation) : Prop :=
  d = F.shift p e ∧ (e ∈ inner p ∨ ∃ s, ports p s = true ∧ e = F.port s ∧ o.side = s.inward)

/-- Two intervals in the tiles `p` and `q` of one row can only meet in equal or neighbouring tiles. -/
theorem row_cases {K p q lo hi lo' hi' : ℤ} (h1 : K * p + lo ≤ K * q + hi')
    (h2 : K * q + lo' ≤ K * p + hi) (hK : 0 < K) (l : 0 ≤ lo) (l' : 0 ≤ lo') (u : hi ≤ K)
    (u' : hi' ≤ K) : p = q ∨ (p = q + 1 ∧ lo = 0 ∧ hi' = K) ∨ (q = p + 1 ∧ lo' = 0 ∧ hi = K) := by
  have a1 : p ≤ q + 1 := by
    by_contra h
    have : K * (q + 2) ≤ K * p := by gcongr; omega
    nlinarith
  have a2 : q ≤ p + 1 := by
    by_contra h
    have : K * (p + 2) ≤ K * q := by gcongr; omega
    nlinarith
  rcases (show p = q ∨ p = q + 1 ∨ q = p + 1 by omega) with h | h | h
  · exact .inl h
  · subst h; refine .inr (.inl ⟨rfl, ?_, ?_⟩) <;> linarith [mul_add K q 1]
  · subst h; refine .inr (.inr ⟨rfl, ?_, ?_⟩) <;> linarith [mul_add K p 1]

/-- The box of a door inside a tile. -/
def innerTest (F : Frame) (d : Ax) : Bool :=
  [false, true].all fun s => [false, true].all fun h =>
    boxTest F.L (d.quad F.L ⟨s, h⟩) 1 (F.K - 1) 1 (F.K - 1)

theorem inBox_inner {d : Ax} (h : innerTest F d = true) (o : Orientation) :
    InBox F d o 1 (F.K - 1) 1 (F.K - 1) := by
  refine inBox_of_test ?_
  simp only [innerTest, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨s, t⟩ := o
  cases s <;> cases t
  exacts [h.1.1, h.1.2, h.2.1, h.2.2]

/-- The boxes of the port doors. -/
theorem inBox_port (s : Side) (o : Orientation) (ho : o.side = s.inward) :
    match s with
    | .left => InBox F (F.port s) o 0 F.L F.a (F.a + F.L)
    | .right => InBox F (F.port s) o (F.K - F.L) F.K F.a (F.a + F.L)
    | .bottom => InBox F (F.port s) o F.a (F.a + F.L) 0 F.L
    | .top => InBox F (F.port s) o F.a (F.a + F.L) (F.K - F.L) F.K := by
  obtain ⟨σ, h⟩ := o
  simp only at ho
  subst ho
  cases s <;> refine inBox_of_test ?_ <;> cases h <;>
    simp [boxTest, Frame.port, Ax.quad, Side.inward]

/-- A door moved into the tile `p` lies in the moved box. -/
theorem InBox.shift {d : Ax} {o : Orientation} {x₀ x₁ y₀ y₁ : ℤ} (h : InBox F d o x₀ x₁ y₀ y₁)
    (p : ℕ × ℕ) : InBox F (F.shift p d) o (F.K * p.1 + x₀) (F.K * p.1 + x₁) (F.K * p.2 + y₀)
      (F.K * p.2 + y₁) := by
  intro v hv
  have := h (v.1 - F.K * p.1, v.2 - F.K * p.2) ?_
  · push_cast
    exact ⟨⟨by linarith [this.1.1], by linarith [this.1.2]⟩, by linarith [this.2.1],
      by linarith [this.2.2]⟩
  · obtain ⟨w, x, y⟩ := d
    obtain ⟨X, Y⟩ := v
    obtain ⟨σ, t⟩ := o
    have e1 (z c : ℝ) : X - c - z = X - (z + c) := by ring
    have e2 (z c : ℝ) : Y - c - z = Y - (z + c) := by ring
    have e3 (z c : ℝ) : z - (X - c) = z + c - X := by ring
    have e4 (z c : ℝ) : z - (Y - c) = z + c - Y := by ring
    have e5 (z c : ℝ) : z + c + F.L = z + F.L + c := by ring
    simp only [Quad.Mem, Ax.quad, Frame.shift] at hv ⊢
    cases w <;> cases t <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, e1, e2, e3, e4] at hv ⊢ <;>
      push_cast at hv ⊢ <;> (try simp only [e5] at hv) <;> exact hv

variable {ports : ℕ × ℕ → Side → Bool} {inner : ℕ × ℕ → List Ax}

/-- **Doors that belong to different tiles do not interfere**, unless they are the same port. -/
theorem owns_separate (hin : ∀ p, ∀ d ∈ inner p, innerTest F d = true) {p q : ℕ × ℕ} {e e' d d' : Ax}
    {o o' : Orientation} (h : Owns F ports inner p e d o) (h' : Owns F ports inner q e' d' o')
    (hc : d.conflict F.L o d' o' = true) : p = q ∨ d = d' := by
  obtain ⟨v, hv, hv'⟩ := (quadConflict_iff _ _ _).1 hc
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  have hL := F.hL; have ha := F.ha; have hK := F.hK
  -- the intervals of both doors in both coordinates
  have key {x₀ x₁ y₀ y₁ x₀' x₁' y₀' y₁' : ℤ} (b : InBox F e o x₀ x₁ y₀ y₁)
      (b' : InBox F e' o' x₀' x₁' y₀' y₁') :
      ((F.K : ℤ) * p.1 + x₀ ≤ F.K * q.1 + x₁' ∧ (F.K : ℤ) * q.1 + x₀' ≤ F.K * p.1 + x₁) ∧
        (F.K : ℤ) * p.2 + y₀ ≤ F.K * q.2 + y₁' ∧ (F.K : ℤ) * q.2 + y₀' ≤ F.K * p.2 + y₁ := by
    have c := b.shift p v hv
    have c' := b'.shift q v hv'
    exact ⟨⟨by exact_mod_cast c.1.1.trans c'.1.2, by exact_mod_cast c'.1.1.trans c.1.2⟩,
      by exact_mod_cast c.2.1.trans c'.2.2, by exact_mod_cast c'.2.1.trans c.2.2⟩
  have fin {x₀ x₁ y₀ y₁ x₀' x₁' y₀' y₁' : ℤ} (b : InBox F e o x₀ x₁ y₀ y₁)
      (b' : InBox F e' o' x₀' x₁' y₀' y₁') (i : (0 ≤ x₀ ∧ x₁ ≤ F.K) ∧ 0 ≤ y₀ ∧ y₁ ≤ F.K)
      (i' : (0 ≤ x₀' ∧ x₁' ≤ F.K) ∧ 0 ≤ y₀' ∧ y₁' ≤ F.K) :
      ((p.1 : ℤ) = q.1 ∨ ((p.1 : ℤ) = q.1 + 1 ∧ x₀ = 0 ∧ x₁' = F.K) ∨
        ((q.1 : ℤ) = p.1 + 1 ∧ x₀' = 0 ∧ x₁ = F.K)) ∧
      ((p.2 : ℤ) = q.2 ∨ ((p.2 : ℤ) = q.2 + 1 ∧ y₀ = 0 ∧ y₁' = F.K) ∨
        ((q.2 : ℤ) = p.2 + 1 ∧ y₀' = 0 ∧ y₁ = F.K)) :=
    let k := key b b'
    ⟨row_cases k.1.1 k.1.2 (by omega) i.1.1 i'.1.1 i.1.2 i'.1.2,
      row_cases k.2.1 k.2.2 (by omega) i.2.1 i'.2.1 i.2.2 i'.2.2⟩
  have same (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := Prod.ext h1 h2
  rcases h with h | ⟨s, -, rfl, hs⟩ <;> rcases h' with h' | ⟨s', -, rfl, hs'⟩
  · have := fin (inBox_inner (hin p e h) o) (inBox_inner (hin q e' h') o') (by omega) (by omega)
    exact .inl (same (by omega) (by omega))
  · have b := inBox_port (F := F) s' o' hs'
    cases s' <;> have := fin (inBox_inner (hin p e h) o) b (by omega) (by omega) <;>
      exact .inl (same (by omega) (by omega))
  · have b := inBox_port (F := F) s o hs
    cases s <;> have := fin b (inBox_inner (hin q e' h') o') (by omega) (by omega) <;>
      exact .inl (same (by omega) (by omega))
  · have b := inBox_port (F := F) s o hs
    have b' := inBox_port (F := F) s' o' hs'
    cases s <;> cases s' <;> have := fin b b' (by omega) (by omega) <;>
      first
        | exact .inl (same (by omega) (by omega))
        | exact or_iff_not_imp_left.2 fun hne => shift_port (s := .left) (by
            simp only [Next]; by_contra hn; exact hne (same (by omega) (by omega)))
        | exact or_iff_not_imp_left.2 fun hne => shift_port (s := .right) (by
            simp only [Next]; by_contra hn; exact hne (same (by omega) (by omega)))
        | exact or_iff_not_imp_left.2 fun hne => shift_port (s := .bottom) (by
            simp only [Next]; by_contra hn; exact hne (same (by omega) (by omega)))
        | exact or_iff_not_imp_left.2 fun hne => shift_port (s := .top) (by
            simp only [Next]; by_contra hn; exact hne (same (by omega) (by omega)))

end Doors.Tiles
