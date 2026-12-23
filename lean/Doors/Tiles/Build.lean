import Doors.Tiles.Formula
import Doors.Tiles.Table

/-!
# The doors of a formula with wires

The input of the construction is the list of the segments of all wires, each with the sign of its
literal, and the list of the tiles in which at least one door has to open outwards.
-/

namespace Doors.Tiles

open Cslib.Logic.PL Cslib.Complexity

/-- A segment of a wire between two neighbouring tiles, with the sign of its literal. -/
abbrev Seg := ((ℕ × ℕ) × (ℕ × ℕ)) × Bool

/-- Decidable form of `Next`. -/
def nextTest (p : ℕ × ℕ) (s : Side) (q : ℕ × ℕ) : Bool :=
  match s with
  | .left => decide (p.1 = q.1 + 1) && decide (p.2 = q.2)
  | .right => decide (q.1 = p.1 + 1) && decide (p.2 = q.2)
  | .bottom => decide (p.2 = q.2 + 1) && decide (p.1 = q.1)
  | .top => decide (q.2 = p.2 + 1) && decide (p.1 = q.1)

theorem nextTest_iff {p q : ℕ × ℕ} {s : Side} : nextTest p s q = true ↔ Next p s q := by
  cases s <;> simp only [nextTest, Next, Bool.and_eq_true, decide_eq_true_eq]

/-- The segment `e` has the sign `b` and leaves the tile `p` at the side `s`. -/
def segTest (p : ℕ × ℕ) (s : Side) (b : Bool) (e : Seg) : Bool :=
  (e.2 == b) && ((decide (e.1.1 = p) && nextTest p s e.1.2) || (decide (e.1.2 = p) && nextTest p s e.1.1))

/-- The sides of `p` at which segments with the sign `b` leave. -/
def signSides (E : List Seg) (b : Bool) (p : ℕ × ℕ) : Four :=
  (E.any (segTest p .left b), E.any (segTest p .right b), E.any (segTest p .bottom b),
    E.any (segTest p .top b))

theorem signSides_get {E : List Seg} {b : Bool} {p : ℕ × ℕ} {s : Side} :
    (signSides E b p).get s = true ↔
      ∃ q, Next p s q ∧ (((p, q), b) ∈ E ∨ ((q, p), b) ∈ E) := by
  have : (signSides E b p).get s = E.any (segTest p s b) := by cases s <;> rfl
  rw [this, List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨x, y⟩, b'⟩, he, h⟩
    simp only [segTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      nextTest_iff] at h
    obtain ⟨rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := h
    · exact ⟨y, h, .inl he⟩
    · exact ⟨x, h, .inr he⟩
  · rintro ⟨q, h, he | he⟩
    · exact ⟨_, he, by simp [segTest, nextTest_iff, h]⟩
    · exact ⟨_, he, by simp [segTest, nextTest_iff, h]⟩

/-- Pointwise `or`. -/
def Four.or (f g : Four) : Four :=
  (f.1 || g.1, f.2.1 || g.2.1, f.2.2.1 || g.2.2.1, f.2.2.2 || g.2.2.2)

@[simp] theorem Four.or_get (f g : Four) (s : Side) : (f.or g).get s = (f.get s || g.get s) := by
  cases s <;> rfl

/-- The kind of the tile `p`. The list `N` contains the tiles in which some door opens outwards. -/
def tileKey (E : List Seg) (N : List (ℕ × ℕ)) (p : ℕ × ℕ) : Key :=
  if p ∈ N then (true, (signSides E true p).or (signSides E false p), (false, false, false, false))
  else (false, signSides E true p, signSides E false p)

theorem tileKey_ports {E : List Seg} {N : List (ℕ × ℕ)} {p : ℕ × ℕ} {s : Side} :
    (tileKey E N p).ports s = true ↔
      ∃ q b, Next p s q ∧ (((p, q), b) ∈ E ∨ ((q, p), b) ∈ E) := by
  have h0 : Four.get (false, false, false, false) s = false := by cases s <;> rfl
  have : (tileKey E N p).ports s = ((signSides E true p).get s || (signSides E false p).get s) := by
    unfold tileKey Key.ports
    split <;> simp [h0]
  rw [this, Bool.or_eq_true, signSides_get, signSides_get]
  constructor
  · rintro (⟨q, h⟩ | ⟨q, h⟩)
    exacts [⟨q, true, h⟩, ⟨q, false, h⟩]
  · rintro ⟨q, b, h⟩
    cases b
    exacts [.inr ⟨q, h⟩, .inl ⟨q, h⟩]

/-- The kind of a tile without ports. -/
def Key.empty : Key := (false, (false, false, false, false), (false, false, false, false))

/-- A set of tiles: the inner doors of every kind of tile, which are correct for the kinds in `good`. -/
structure TileSet where
  /-- The measures of the tiles. -/
  F : Frame
  /-- The inner doors. -/
  inner : Key → List Ax
  /-- The kinds that are available. -/
  good : Key → Bool
  check : ∀ k, good k = true → checkTile F k (inner k) = true
  empty : inner .empty = []

variable (𝒯 : TileSet)

/-- The doors of the tile `p` with the kind `k`. -/
def tileDoors (p : ℕ × ℕ) (k : Key) : List Ax :=
  ((sides.filter k.ports).map 𝒯.F.port ++ 𝒯.inner k).map (𝒯.F.shift p)

/-- All doors, for the tiles in the list `T`. -/
def doorsOf (E : List Seg) (N T : List (ℕ × ℕ)) : List Ax :=
  (T.flatMap fun p => tileDoors 𝒯 p (tileKey E N p)).dedup

/-! ### The tiles of Chapter 3 -/

/-- The kinds of tiles with at most three ports. -/
def Key.small (k : Key) : Bool :=
  (sides.any fun s => !k.ports s) && (sides.all fun s => !(k.2.1.get s && k.2.2.get s)) &&
    (!k.1 || decide (k.2.2 = (false, false, false, false)))

/-- All kinds. -/
def allKeys : List Key :=
  [false, true].flatMap fun b => allFour.flatMap fun P => allFour.map fun N => (b, P, N)

theorem mem_allKeys (k : Key) : k ∈ allKeys := by
  obtain ⟨b, P, N⟩ := k
  refine List.mem_flatMap.2 ⟨b, by cases b <;> decide, List.mem_flatMap.2 ⟨P, mem_allFour P, ?_⟩⟩
  exact List.mem_map.2 ⟨N, mem_allFour N, rfl⟩

set_option maxRecDepth 100000 in
theorem all_small_ok : (allKeys.all fun k => !k.small || checkTile frame k k.inner) = true := by
  decide +kernel

theorem check_of_small {k : Key} (h : k.small = true) : checkTile frame k k.inner = true := by
  have := List.all_eq_true.1 all_small_ok k (mem_allKeys k)
  simpa [h] using this

/-- The tiles of Chapter 3, for all kinds with at most three ports. -/
def placementTiles : TileSet where
  F := frame
  inner := Key.inner
  good := Key.small
  check _ h := check_of_small h
  empty := by decide +kernel

/-! ### All kinds of tiles that occur are correct -/

variable {𝒯}

theorem localOK_tile {k : Key} (h : 𝒯.good k = true) (S : Side → Bool) :
    LocalOK 𝒯.F k.ports S (𝒯.inner k) ↔ k.allowed S = true := by
  have hc := 𝒯.check k h
  rw [checkTile, Bool.and_eq_true, List.all_eq_true (l := allFour)] at hc
  have := hc.2 (Four.of S) (mem_allFour _)
  rw [Four.get_of, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  rw [localOK_iff this.1, ← this.2]

theorem inner_ok {k : Key} (h : 𝒯.good k = true) : ∀ d ∈ 𝒯.inner k, innerTest 𝒯.F d = true := by
  have hc := 𝒯.check k h
  rw [checkTile, Bool.and_eq_true, List.all_eq_true] at hc
  exact hc.1

variable (𝒯) in
/-- The input of the construction is consistent. -/
structure SegsOK (E : List Seg) (N T : List (ℕ × ℕ)) : Prop where
  small : ∀ p, 𝒯.good (tileKey E N p) = true
  next : ∀ e ∈ E, ∃ s, Next e.1.1 s e.1.2
  mem : ∀ e ∈ E, e.1.1 ∈ T ∧ e.1.2 ∈ T
  sub : ∀ p ∈ N, p ∈ T

theorem world {E : List Seg} {N T : List (ℕ × ℕ)} (h : SegsOK 𝒯 E N T) :
    World 𝒯.F (doorsOf 𝒯 E N T) (fun p => (tileKey E N p).ports) (fun p => 𝒯.inner (tileKey E N p)) where
  nodup := List.nodup_dedup _
  mem d := by
    have key (p : ℕ × ℕ) : d ∈ tileDoors 𝒯 p (tileKey E N p) ↔
        (∃ e ∈ 𝒯.inner (tileKey E N p), d = 𝒯.F.shift p e) ∨
          ∃ s, (tileKey E N p).ports s = true ∧ d = 𝒯.F.shift p (𝒯.F.port s) := by
      simp only [tileDoors, List.mem_map, List.mem_append, List.mem_filter, mem_sides, true_and]
      constructor
      · rintro ⟨e, ⟨s, hs, rfl⟩ | he, rfl⟩
        exacts [.inr ⟨s, hs, rfl⟩, .inl ⟨e, he, rfl⟩]
      · rintro (⟨e, he, rfl⟩ | ⟨s, hs, rfl⟩)
        exacts [⟨e, .inr he, rfl⟩, ⟨_, .inl ⟨s, hs, rfl⟩, rfl⟩]
    rw [doorsOf, List.mem_dedup, List.mem_flatMap]
    constructor
    · rintro ⟨p, -, hp⟩
      exact ⟨p, (key p).1 hp⟩
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_, (key p).2 hp⟩
      -- tiles outside `T` have no doors
      by_contra hT
      have hports (s : Side) : (tileKey E N p).ports s = false := by
        by_contra hs
        obtain ⟨q, b, -, he | he⟩ := tileKey_ports.1 (by simpa using hs)
        · exact hT (h.mem _ he).1
        · exact hT (h.mem _ he).2
      have hk : tileKey E N p = .empty := by
        have hN : p ∉ N := fun hN => hT (h.sub p hN)
        have e : tileKey E N p = (false, signSides E true p, signSides E false p) := by
          rw [tileKey, ite_eq_right hN]
        have h1 (s : Side) : (signSides E true p).get s = false ∧ (signSides E false p).get s = false := by
          have := hports s
          rw [e] at this
          simpa [Key.ports] using this
        rw [e, Key.empty]
        have a := h1 .left; have b := h1 .right; have c := h1 .bottom; have d := h1 .top
        simp only [Four.get] at a b c d
        ext1
        · rfl
        · ext1 <;> ext <;> simp [a, b, c, d]
      rcases hp with ⟨e, he, -⟩ | ⟨s, hs, -⟩
      · rw [hk, 𝒯.empty] at he; exact absurd he (List.not_mem_nil)
      · rw [hports s] at hs; exact absurd hs (by decide)
  glue p s q hq := by
    rw [Bool.eq_iff_iff, tileKey_ports, tileKey_ports]
    constructor
    · rintro ⟨q', b, hq', he⟩
      obtain rfl := hq.unique hq'
      exact ⟨p, b, hq.symm, he.symm⟩
    · rintro ⟨p', b, hp', he⟩
      obtain rfl := hq.symm.unique hp'
      exact ⟨q, b, hq, he.symm⟩
  next p s hs := by
    obtain ⟨q, b, hq, -⟩ := tileKey_ports.1 hs
    exact ⟨q, hq⟩
  inner_ok p := inner_ok (h.small p)

/-- The doors can be placed legally if and only if the ports can be directed consistently such that
every tile allows the directions of its ports. -/
theorem exists_legal_doorsOf_iff {E : List Seg} {N T : List (ℕ × ℕ)} (h : SegsOK 𝒯 E N T) :
    (∃ o, LegalOn 𝒯.F.L (doorsOf 𝒯 E N T) o) ↔ ∃ S : ℕ × ℕ → Side → Bool,
      (∀ p s q, Next p s q → (tileKey E N p).ports s = true → S p s = !S q s.opp) ∧
        ∀ p, (tileKey E N p).allowed (S p) = true := by
  refine ((world h).exists_legal_iff).trans (exists_congr fun S => and_congr_right fun _ => ?_)
  exact forall_congr' fun p => localOK_tile (h.small p) (S p)

end Doors.Tiles
