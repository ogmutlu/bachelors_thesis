import Doors.ETR.TileSem
import Doors.Hypotheses

/-!
# Grids of tiles

A grid has `C` columns and `R` rows of tiles; the tiles in column `C` and in row `R` only supply the
right and the top corners of their neighbors. Each tile owns ten variables: its left corner, its
bottom corner and eight inner variables. Its constraints are numbered type by type, in the order of
the tiles, as ETR-INV* requires.
-/

namespace Doors.ETR.StageB

open Doors Doors.ETR

section

variable (R C : ℕ) (K : ℕ → ℕ → TK)

/-- The number of the variable `k < 10` of the tile in column `e` and row `w`. -/
def num (e w k : ℕ) : ℕ := 10 * ((R + 1) * e + w) + k

/-- The number of a name in a tile. -/
def glob (e w : ℕ) : ℕ → ℕ
  | 0 => num R e w 0 | 1 => num R e w 1 | 2 => num R (e + 1) w 0 | 3 => num R e (w + 1) 1
  | v + 4 => num R e w (v + 2)

/-- The name of a variable of a tile. -/
def nameOf (k : ℕ) : ℕ := if k < 2 then k else k + 2

/-- A local bar, placed in the tile in column `e` and row `w`. All widths are multiplied by `R + 1`, so that
columns in different rows differ. -/
def place (e w : ℕ) (b : ℕ × ℕ × ℕ) : Bar :=
  ⟨(64 * e + b.1) * (R + 1), (64 * e + b.2.1) * (R + 1) + R, 32 * w + b.2.2⟩

/-- The kind of a tile; the tiles on the boundary are empty. -/
def kindAt (e w : ℕ) : TK := if e < C ∧ w < R then K e w else .empty

/-- The bar of a variable, from its number. -/
def barOf (i : ℕ) : Bar :=
  place R (i / 10 / (R + 1)) (i / 10 % (R + 1)) ((kindAt R C K (i / 10 / (R + 1)) (i / 10 % (R + 1))).bar (nameOf (i % 10)))

/-- The number of variables. -/
def count : ℕ := 10 * ((R + 1) * (C + 1))

/-- The inner tiles, column by column. -/
def tiles : List (ℕ × ℕ) := (List.range C).flatMap fun e => (List.range R).map fun w => (e, w)

/-- A constraint of a tile: the atom on local names, its bar and its columns. -/
abbrev LCon := Atom × (ℕ × ℕ × ℕ) × List ℕ

/-- The constraints of type `t`, with their tiles. -/
def recs (t : ℕ) : List ((ℕ × ℕ) × LCon) :=
  (tiles R C).flatMap fun p => ((K p.1 p.2).cons.filter fun c => c.1.1 = t).map fun c => (p, c)

/-- All constraints, type by type. -/
def allRecs : List ((ℕ × ℕ) × LCon) :=
  recs R C K 0 ++ recs R C K 1 ++ recs R C K 2 ++ recs R C K 3 ++ recs R C K 4

/-- The atom of a constraint, on global numbers. -/
def gatom (r : (ℕ × ℕ) × LCon) : Atom :=
  (r.2.1.1, glob R r.1.1 r.1.2 r.2.1.2.1, glob R r.1.1 r.1.2 r.2.1.2.2.1, glob R r.1.1 r.1.2 r.2.1.2.2.2)

/-- The bar of a constraint. -/
def gbar (r : (ℕ × ℕ) × LCon) : Bar := place R r.1.1 r.1.2 r.2.2.1

/-- The columns of a constraint. -/
def gcols (r : (ℕ × ℕ) × LCon) : List ℕ := r.2.2.2.map fun x => (64 * r.1.1 + x) * (R + 1) + r.1.2

/-- The variables of a constraint, one per incidence. -/
def gnames (r : (ℕ × ℕ) × LCon) : List ℕ := (names r.2.1).map (glob R r.1.1 r.1.2)

/-- **The system of a grid.** -/
def system : ETRInv where
  numVars := count R C
  one := (recs R C K 0).map fun r => (gatom R r).2.1
  addLe := (recs R C K 1).map fun r => (((gatom R r).2.1, (gatom R r).2.2.1), (gatom R r).2.2.2)
  addGe := (recs R C K 2).map fun r => (((gatom R r).2.1, (gatom R r).2.2.1), (gatom R r).2.2.2)
  mulLe := (recs R C K 3).map fun r => ((gatom R r).2.1, (gatom R r).2.2.1)
  mulGe := (recs R C K 4).map fun r => ((gatom R r).2.1, (gatom R r).2.2.1)

/-- **The drawn system of a grid.** -/
def drawn : DrawnETRInv where
  system := system R C K
  bars := (List.range (count R C)).map (barOf R C K) ++ (allRecs R C K).map (gbar R)
  columns := (allRecs R C K).flatMap (gcols R)

end

section

variable {R C : ℕ} {K : ℕ → ℕ → TK}

/-! ### Numbers -/

theorem num_div {e w k : ℕ} (hw : w ≤ R) (hk : k < 10) :
    num R e w k / 10 / (R + 1) = e ∧ num R e w k / 10 % (R + 1) = w ∧ num R e w k % 10 = k := by
  have h1 : num R e w k / 10 = (R + 1) * e + w := by unfold num; omega
  have h2 : num R e w k % 10 = k := by unfold num; omega
  rw [h1, h2]
  exact ⟨by rw [Nat.mul_add_div (Nat.succ_pos R), Nat.div_eq_of_lt (Nat.lt_succ_of_le hw), Nat.add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hw)], rfl⟩

theorem num_inj {e w k e' w' k' : ℕ} (hw : w ≤ R) (hk : k < 10) (hw' : w' ≤ R) (hk' : k' < 10)
    (h : num R e w k = num R e' w' k') : e = e' ∧ w = w' ∧ k = k' := by
  obtain ⟨a1, a2, a3⟩ := num_div (e := e) hw hk
  obtain ⟨b1, b2, b3⟩ := num_div (e := e') hw' hk'
  rw [h] at a1 a2 a3
  exact ⟨a1.symm.trans b1, a2.symm.trans b2, a3.symm.trans b3⟩

theorem barOf_num {e w k : ℕ} (hw : w ≤ R) (hk : k < 10) :
    barOf R C K (num R e w k) = place R e w ((kindAt R C K e w).bar (nameOf k)) := by
  obtain ⟨a1, a2, a3⟩ := num_div (e := e) hw hk
  rw [barOf, a1, a2, a3]

theorem num_lt {e w k : ℕ} (he : e ≤ C) (hw : w ≤ R) (hk : k < 10) : num R e w k < count R C := by
  unfold num count
  have h1 : (R + 1) * e + (R + 1) ≤ (R + 1) * (C + 1) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.succ_le_succ he)
  omega

theorem exists_num {i : ℕ} (h : i < count R C) : ∃ e w k, i = num R e w k ∧ e ≤ C ∧ w ≤ R ∧ k < 10 := by
  refine ⟨i / 10 / (R + 1), i / 10 % (R + 1), i % 10, ?_, ?_, Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos R)),
    Nat.mod_lt _ (by omega)⟩
  · unfold num; rw [Nat.div_add_mod, Nat.div_add_mod]
  · refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    refine Nat.div_lt_of_lt_mul ?_
    unfold count at h
    rw [mul_comm (R + 1), ← mul_assoc]; linarith [Nat.mul_comm 10 ((C + 1) * (R + 1)), Nat.mul_comm (R + 1) (C + 1)]

theorem nameOf_lt {k : ℕ} (hk : k < 10) : nameOf k < 12 ∧ nameOf k ≠ 2 ∧ nameOf k ≠ 3 := by
  unfold nameOf; split <;> omega

theorem nameOf_inj {k k' : ℕ} (h : nameOf k = nameOf k') : k = k' := by
  unfold nameOf at h; split at h <;> split at h <;> omega

/-- Every name has a number, with a place in the grid. -/
theorem glob_num {e w v : ℕ} (hv : v < 12) : ∃ e' w' k, glob R e w v = num R e' w' k ∧ k < 10 ∧
    ((e' = e ∧ w' = w ∧ nameOf k = v ∧ v ≠ 2 ∧ v ≠ 3) ∨ (v = 2 ∧ e' = e + 1 ∧ w' = w ∧ k = 0) ∨
      (v = 3 ∧ e' = e ∧ w' = w + 1 ∧ k = 1)) := by
  rcases v with _ | _ | _ | _ | v
  · exact ⟨e, w, 0, rfl, by omega, .inl ⟨rfl, rfl, rfl, by omega, by omega⟩⟩
  · exact ⟨e, w, 1, rfl, by omega, .inl ⟨rfl, rfl, rfl, by omega, by omega⟩⟩
  · exact ⟨e + 1, w, 0, rfl, by omega, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨e, w + 1, 1, rfl, by omega, .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact ⟨e, w, v + 2, rfl, by omega, .inl ⟨rfl, rfl, by unfold nameOf; split <;> omega, by omega, by omega⟩⟩

theorem glob_lt {e w v : ℕ} (he : e < C) (hw : w < R) (hv : v < 12) : glob R e w v < count R C := by
  obtain ⟨e', w', k, h, hk, h' | h' | h'⟩ := glob_num (R := R) (e := e) (w := w) hv <;> rw [h] <;>
    exact num_lt (by omega) (by omega) hk

theorem kindAt_eq {e w : ℕ} (he : e < C) (hw : w < R) : kindAt R C K e w = K e w := by
  simp [kindAt, he, hw]

/-- The bar of a name lies as in the drawing of the tile. -/
theorem bar_glob {e w v : ℕ} (he : e < C) (hw : w < R) (hv : v < 12) :
    barOf R C K (glob R e w v) = place R e w ((K e w).bar v) := by
  obtain ⟨e', w', k, h, hk, ⟨h1, h2, h', -⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩ :=
    glob_num (R := R) (e := e) (w := w) hv
  · rw [h, barOf_num (by omega) hk, h', h1, h2, kindAt_eq he hw]
  · subst h1 h2 h3 h4
    rw [h, barOf_num (by omega) (by omega), show nameOf 0 = 0 from rfl, (corner_bars _).1, (corner_bars _).2.2.1,
      place, place]
    simp only [Bar.mk.injEq]
    repeat' constructor

  · subst h1 h2 h3 h4
    rw [h, barOf_num (by omega) (by omega), show nameOf 1 = 1 from rfl, (corner_bars _).2.1, (corner_bars _).2.2.2,
      place, place]
    simp only [Bar.mk.injEq]
    repeat' constructor


theorem glob_inj {e w v v' : ℕ} (hw : w < R) (hv : v < 12) (hv' : v' < 12) (h : glob R e w v = glob R e w v') :
    v = v' := by
  obtain ⟨e1, w1, k, h1, hk, c⟩ := glob_num (R := R) (e := e) (w := w) hv
  obtain ⟨e2, w2, k', h2, hk', c'⟩ := glob_num (R := R) (e := e) (w := w) hv'
  rw [h1, h2] at h
  have b1 : w1 ≤ R := by omega
  have b2 : w2 ≤ R := by omega
  obtain ⟨x1, x2, x3⟩ := num_inj b1 hk b2 hk' h
  subst x1 x2 x3
  rcases c with ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases c' with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;> omega

/-! ### Regions -/

theorem scaled {a b w : ℕ} (hw : w ≤ R) : (a * (R + 1) ≤ b * (R + 1) + w ↔ a ≤ b) ∧
    (b * (R + 1) + w ≤ a * (R + 1) + R ↔ b ≤ a) := by
  constructor
  · constructor
    · intro h
      by_contra hc
      have : (b + 1) * (R + 1) ≤ a * (R + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    · intro h; exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)
  · constructor
    · intro h
      by_contra hc
      have : (a + 1) * (R + 1) ≤ b * (R + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    · intro h; have := Nat.mul_le_mul_right (R + 1) h; omega

theorem apart {a b : ℕ} (h : a < b) : a * (R + 1) + R < b * (R + 1) := by
  have : (a + 1) * (R + 1) ≤ b * (R + 1) := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this; omega

/-- The shapes of local bars: the left corner, the bottom corner, or an inner bar. -/
def Shape (b : ℕ × ℕ × ℕ) : Prop :=
  b = (54, 69, 16) ∨ b = (72, 118, 0) ∨ (64 ≤ b.1 ∧ b.1 ≤ b.2.1 ∧ b.2.1 < 128 ∧ 0 < b.2.2 ∧ b.2.2 < 32)

/-- Global bars at the same height are disjoint. -/
def BarApart (b c : Bar) : Prop := b.height = c.height → b.right < c.left ∨ c.right < b.left

theorem shape_bar (k : TK) {v : ℕ} (hv : v < 12) (h2 : v ≠ 2) (h3 : v ≠ 3) : Shape (k.bar v) := by
  obtain ⟨c0, c1, -, -⟩ := corner_bars k
  rcases Nat.lt_or_ge v 4 with h | h
  · interval_cases v
    · exact .inl c0
    · exact .inr (.inl c1)
    · omega
    · omega
  · exact .inr (.inr (inner_bars k v hv h))

theorem shape_con {k : TK} {c : LCon} (hc : c ∈ k.cons) : Shape c.2.1 := by
  obtain ⟨-, -, -, -, a1, a2, a3, a4, a5, -⟩ := cons_ok k c hc
  exact .inr (.inr ⟨a1, a2, a3, a4, a5⟩)

/-- Bars of different tiles at the same height are disjoint, except for a left corner and its left neighbor. -/
theorem place_apart {e w e' w' : ℕ} {b b' : ℕ × ℕ × ℕ} (hb : Shape b) (hb' : Shape b')
    (h1 : ¬ (e = e' ∧ w = w')) (h2 : ¬ (e' = e + 1 ∧ w' = w ∧ b'.1 = 54))
    (h3 : ¬ (e = e' + 1 ∧ w = w' ∧ b.1 = 54)) : BarApart (place R e w b) (place R e' w' b') := by
  intro hh
  simp only [place] at hh ⊢
  suffices 64 * e + b.2.1 < 64 * e' + b'.1 ∨ 64 * e' + b'.2.1 < 64 * e + b.1 by
    rcases this with h | h
    · exact .inl (apart h)
    · exact .inr (apart h)
  rcases hb with rfl | rfl | ⟨a1, a2, a3, a4, a5⟩ <;> rcases hb' with rfl | rfl | ⟨b1, b2, b3, b4, b5⟩ <;>
    (try dsimp only at hh h2 h3 ⊢) <;> omega

/-- A column of the tile in column `e` and row `w` misses the bars of other tiles between its ends. -/
theorem place_outside {e w e' w' x h1 h2 : ℕ} {b' : ℕ × ℕ × ℕ} (hb' : Shape b') (hx1 : 64 ≤ x) (hx2 : x < 128)
    (hw : w < R) (hh1 : h1 ≤ 32) (hh2 : h2 ≤ 32)
    (hl : (place R e' w' b').left ≤ (64 * e + x) * (R + 1) + w)
    (hr : (64 * e + x) * (R + 1) + w ≤ (place R e' w' b').right)
    (n1 : ¬ (e' = e ∧ w' = w)) (n2 : ¬ (e' = e + 1 ∧ w' = w ∧ b'.1 = 54))
    (n3 : ¬ (e' = e ∧ w' = w + 1 ∧ b'.2.2 = 0)) :
    Outside (place R e' w' b').height (32 * w + h1) (32 * w + h2) := by
  simp only [place] at hl hr ⊢
  have l := (scaled (R := R) hw.le).1.1 hl
  have r := (scaled (R := R) hw.le).2.1 hr
  unfold Outside
  rcases hb' with rfl | rfl | ⟨b1, b2, b3, b4, b5⟩ <;> (try dsimp only at l r n2 n3 ⊢) <;> omega

/-! ### The constraints -/

theorem mem_tiles {p : ℕ × ℕ} : p ∈ tiles R C ↔ p.1 < C ∧ p.2 < R := by
  obtain ⟨e, w⟩ := p
  simp only [tiles, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨e', he, w', hw, rfl, rfl⟩; exact ⟨he, hw⟩
  · rintro ⟨he, hw⟩; exact ⟨e, he, w, hw, rfl, rfl⟩

theorem mem_recs {t : ℕ} {r : (ℕ × ℕ) × LCon} :
    r ∈ recs R C K t ↔ r.1.1 < C ∧ r.1.2 < R ∧ r.2 ∈ (K r.1.1 r.1.2).cons ∧ r.2.1.1 = t := by
  obtain ⟨⟨e, w⟩, c⟩ := r
  simp only [recs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_tiles]
  constructor
  · rintro ⟨p, hp, c', ⟨hc, ht⟩, h⟩; cases h; exact ⟨hp.1, hp.2, hc, ht⟩
  · rintro ⟨he, hw, hc, ht⟩; exact ⟨(e, w), ⟨he, hw⟩, c, ⟨hc, ht⟩, rfl⟩

theorem mem_allRecs {r : (ℕ × ℕ) × LCon} :
    r ∈ allRecs R C K ↔ r.1.1 < C ∧ r.1.2 < R ∧ r.2 ∈ (K r.1.1 r.1.2).cons := by
  simp only [allRecs, List.mem_append, mem_recs]
  constructor
  · rintro ((((h | h) | h) | h) | h) <;> exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨he, hw, hc⟩
    have := (cons_ok _ _ hc).1
    have : r.2.1.1 = 0 ∨ r.2.1.1 = 1 ∨ r.2.1.1 = 2 ∨ r.2.1.1 = 3 ∨ r.2.1.1 = 4 := by omega
    rcases this with h | h | h | h | h
    · exact .inl (.inl (.inl (.inl ⟨he, hw, hc, h⟩)))
    · exact .inl (.inl (.inl (.inr ⟨he, hw, hc, h⟩)))
    · exact .inl (.inl (.inr ⟨he, hw, hc, h⟩))
    · exact .inl (.inr ⟨he, hw, hc, h⟩)
    · exact .inr ⟨he, hw, hc, h⟩

theorem tiles_nodup : (tiles R C).Nodup := by
  unfold tiles
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => (List.nodup_range).map (fun a b h => by simpa using h), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
  rintro x ⟨w, -, rfl⟩ ⟨w', -, h⟩
  exact hab (Prod.mk.inj h).1.symm

theorem recs_nodup (t : ℕ) : (recs R C K t).Nodup := by
  unfold recs
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => ((cons_nodup _).filter _).map (fun a b h => (Prod.mk.inj h).2), ?_⟩
  refine tiles_nodup.pairwise_of_forall_ne fun a _ b _ hab => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro x ⟨c, -, rfl⟩ ⟨c', -, h⟩
  exact hab (Prod.mk.inj h).1.symm

theorem allRecs_nodup : (allRecs R C K).Nodup := by
  have ty : ∀ {t r}, r ∈ recs R C K t → r.2.1.1 = t := fun h => (mem_recs.1 h).2.2.2
  have ne : ∀ {t t' : ℕ} {a b : (ℕ × ℕ) × LCon}, a.2.1.1 = t → b.2.1.1 = t' → t ≠ t' → a ≠ b := by
    rintro t t' a b rfl rfl h rfl; exact h rfl
  unfold allRecs
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨recs_nodup 0,
    recs_nodup 1, fun a ha b hb => ne (ty ha) (ty hb) (by omega)⟩, recs_nodup 2, fun a ha b hb => ?_⟩, recs_nodup 3,
    fun a ha b hb => ?_⟩, recs_nodup 4, fun a ha b hb => ?_⟩
  · simp only [List.mem_append] at ha
    rcases ha with ha | ha <;> exact ne (ty ha) (ty hb) (by omega)
  · simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha <;> exact ne (ty ha) (ty hb) (by omega)
  · simp only [List.mem_append] at ha
    rcases ha with ((ha | ha) | ha) | ha <;> exact ne (ty ha) (ty hb) (by omega)

theorem names_glob_nodup {e w : ℕ} (hw : w < R) {c : LCon} {k : TK} (hc : c ∈ k.cons) :
    ((names c.1).map (glob R e w)).Nodup := by
  obtain ⟨-, hlt, hnd, -⟩ := cons_ok k c hc
  exact hnd.map_on fun a ha b hb h => glob_inj hw (hlt a ha) (hlt b hb) h

theorem names_eq {c : LCon} {k : TK} (hc : c ∈ k.cons) :
    (c.1.1 = 0 → names c.1 = [c.1.2.1]) ∧ (c.1.1 = 1 ∨ c.1.1 = 2 → names c.1 = [c.1.2.1, c.1.2.2.1, c.1.2.2.2]) ∧
      (c.1.1 = 3 ∨ c.1.1 = 4 → names c.1 = [c.1.2.1, c.1.2.2.1]) := by
  refine ⟨fun h => by simp [names, h], fun h => ?_, fun h => ?_⟩
  · have : c.1.1 ≠ 0 := by omega
    simp [names, this, show c.1.1 ≤ 2 by omega]
  · have : c.1.1 ≠ 0 := by omega
    simp [names, this, show ¬ c.1.1 ≤ 2 by omega]

theorem constraintVars_eq : (system R C K).constraintVars = (allRecs R C K).map (gnames R) := by
  have g : ∀ {t} {r : (ℕ × ℕ) × LCon}, r ∈ recs R C K t → r.1.2 < R ∧ r.2 ∈ (K r.1.1 r.1.2).cons ∧ r.2.1.1 = t :=
    fun h => ⟨(mem_recs.1 h).2.1, (mem_recs.1 h).2.2⟩
  have e0 : ((recs R C K 0).map fun r => (gatom R r).2.1).map (fun x => [x]) = (recs R C K 0).map (gnames R) := by
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨-, hc, ht⟩ := g hr
    simp [gnames, gatom, (names_eq hc).1 ht]
  have e1 : ∀ t, t = 1 ∨ t = 2 → ((recs R C K t).map fun r => (((gatom R r).2.1, (gatom R r).2.2.1),
      (gatom R r).2.2.2)).map (fun c => [c.1.1, c.1.2, c.2].dedup) = (recs R C K t).map (gnames R) := by
    intro t ht'
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨hw, hc, ht⟩ := g hr
    have hn := names_glob_nodup (e := r.1.1) hw hc
    rw [(names_eq hc).2.1 (by omega)] at hn
    simp only [Function.comp, gnames, gatom, (names_eq hc).2.1 (by omega)]
    exact hn.dedup
  have e3 : ∀ t, t = 3 ∨ t = 4 → ((recs R C K t).map fun r => ((gatom R r).2.1, (gatom R r).2.2.1)).map
      (fun c => [c.1, c.2].dedup) = (recs R C K t).map (gnames R) := by
    intro t ht'
    rw [List.map_map]
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨hw, hc, ht⟩ := g hr
    have hn := names_glob_nodup (e := r.1.1) hw hc
    rw [(names_eq hc).2.2 (by omega)] at hn
    simp only [Function.comp, gnames, gatom, (names_eq hc).2.2 (by omega)]
    exact hn.dedup
  simp only [ETRInv.constraintVars, system, List.map_append, allRecs, List.append_assoc]
  rw [e0, e1 1 (by omega), e1 2 (by omega), e3 3 (by omega), e3 4 (by omega)]

/-! ### Edges and columns -/

theorem zip_flatMap {α β γ : Type*} {l : List α} {f : α → List β} {g : α → List γ}
    (h : ∀ a ∈ l, (f a).length = (g a).length) :
    (l.flatMap f).zip (l.flatMap g) = l.flatMap fun a => (f a).zip (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [List.zip_append (h a List.mem_cons_self), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem gcols_length {r : (ℕ × ℕ) × LCon} (hr : r ∈ allRecs R C K) : (gcols R r).length = (gnames R r).length := by
  obtain ⟨-, -, hc⟩ := mem_allRecs.1 hr
  simp [gcols, gnames, (cons_ok _ _ hc).2.2.2.1]

theorem edges_eq : (system R C K).incidenceGraph.edges =
    (allRecs R C K).zipIdx.flatMap fun p => (gnames R p.1).map fun x => (x, count R C + p.2) := by
  simp only [ETRInv.incidenceGraph, constraintVars_eq, List.zipIdx_map, List.flatMap_map]
  rfl

theorem columns_eq : (allRecs R C K).flatMap (gcols R) = (allRecs R C K).zipIdx.flatMap fun p => gcols R p.1 := by
  conv_lhs => rw [← List.zipIdx_map_fst 0 (allRecs R C K)]
  rw [List.flatMap_map]

theorem zipIdx_mem {p : ((ℕ × ℕ) × LCon) × ℕ} (hp : p ∈ (allRecs R C K).zipIdx) : p.1 ∈ allRecs R C K := by
  obtain ⟨r, j⟩ := p
  obtain ⟨hj, hr⟩ := List.mem_zipIdx' hp
  rw [hr]
  exact List.getElem_mem _

theorem edges_zip : (system R C K).incidenceGraph.edges.zip ((allRecs R C K).flatMap (gcols R)) =
    (allRecs R C K).zipIdx.flatMap fun p => ((gnames R p.1).map fun x => (x, count R C + p.2)).zip (gcols R p.1) := by
  rw [edges_eq, columns_eq, zip_flatMap]
  intro p hp
  rw [List.length_map, gcols_length (zipIdx_mem hp)]

theorem columns_length : ((allRecs R C K).flatMap (gcols R)).length = (system R C K).incidenceGraph.edges.length := by
  rw [edges_eq, columns_eq, List.length_flatMap, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [List.length_map, gcols_length (zipIdx_mem hp)]

/-- The edge number `i` belongs to an incidence of a tile's constraint. -/
theorem edge_col {i : ℕ} (hi : i < (system R C K).incidenceGraph.edges.length) :
    ∃ j, ∃ hj : j < (allRecs R C K).length, ∃ q ∈ (names (allRecs R C K)[j].2.1).zip (allRecs R C K)[j].2.2.2,
      (system R C K).incidenceGraph.edges[i] = (glob R (allRecs R C K)[j].1.1 (allRecs R C K)[j].1.2 q.1, count R C + j) ∧
      ((allRecs R C K).flatMap (gcols R)).getD i 0 =
        (64 * (allRecs R C K)[j].1.1 + q.2) * (R + 1) + (allRecs R C K)[j].1.2 := by
  have hl := columns_length (R := R) (C := C) (K := K)
  have hmem : ((system R C K).incidenceGraph.edges[i], ((allRecs R C K).flatMap (gcols R))[i]'(by omega)) ∈
      (system R C K).incidenceGraph.edges.zip ((allRecs R C K).flatMap (gcols R)) := by
    rw [← List.getElem_zip (h := by rw [List.length_zip, hl]; simpa using hi)]
    exact List.getElem_mem _
  rw [edges_zip, List.mem_flatMap] at hmem
  obtain ⟨⟨r, j⟩, hp, hq⟩ := hmem
  obtain ⟨hj, hr⟩ := List.mem_zipIdx' hp
  dsimp only at hq
  rw [hr] at hq
  simp only [gnames, gcols, List.map_map, List.zip_map, List.mem_map] at hq
  obtain ⟨q, hq, he⟩ := hq
  simp only [Function.comp, Prod.map, Prod.mk.injEq] at he
  refine ⟨j, hj, q, hq, he.1.symm, ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega), ← he.2]

end

end Doors.ETR.StageB
