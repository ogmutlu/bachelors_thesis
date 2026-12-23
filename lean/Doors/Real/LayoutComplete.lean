import Doors.Real.LayoutSound

/-!
# From a solution to a placement
-/

namespace Doors.Real

/-- The variable of a tile that a lane reads. -/
def inVar : Kind → Lane → Fin 3
  | .sum _ _, .L => 2
  | .sum _ _, .R => 0
  | .sum _ _, _ => 1
  | .inv _, .L => 2
  | _, _ => 0

/-- The lane carries `7 - t`. -/
def outNeg : Kind → Lane → Bool
  | .port _ neg, .U => neg
  | .port _ neg, .D => neg
  | _, _ => false

/-- The shift along a lane. -/
def Lane.along (l : Lane) (A : Piece) : Option (Fin 3 × Bool) := if l.dir.1 = 0 then A.sy else A.sx

/-- The lane goes to the left or down. -/
def Lane.back : Lane → Bool
  | .L => true | .D => true | _ => false

theorem out_table : ∀ k l, leavesB k l = true →
    l.along (pieceAt k (outIdx k l)) = some (0, Bool.xor (outNeg k l) l.back) := by decide +kernel

theorem in_table : ∀ k l, entersB k l = true →
    l.along (pieceAt k (inIdx k l)) = some (inVar k l, l.back) := by decide +kernel

theorem push_along (l : Lane) (A : Piece) (x : Fin 3 → ℝ) {v : Fin 3} {neg : Bool}
    (h : l.along A = some (v, Bool.xor neg l.back)) : l.push (A.shiftAt x) = if neg = true then 7 - x v else x v := by
  cases l <;> cases neg <;> simp [Lane.along, Lane.dir, Lane.back] at h <;>
    simp [Lane.push, Piece.shiftAt, h, sval]

theorem outVal_eq {k : Kind} {l : Lane} (h : leavesB k l = true) (x : Fin 3 → ℝ) :
    outVal k x l = if outNeg k l = true then 7 - x 0 else x 0 := push_along l _ x (out_table k l h)

theorem inVal_eq {k : Kind} {l : Lane} (h : entersB k l = true) (x : Fin 3 → ℝ) : inVal k x l = x (inVar k l) := by
  have := push_along l (pieceAt k (inIdx k l)) x (v := inVar k l) (neg := false) (by simpa using in_table k l h)
  simpa [inVal] using this

/-- What a non-empty tile says about the wires. -/
theorem tile_cases (W : List Wire) (hG : Good W) {c r : ℕ} (hk : tileAt W c r ≠ .empty) : ∃ w ∈ W,
    (r = w.a ∧ w.lo ≤ c ∧ c ≤ w.hi ∧ ((tileAt W c r = .belt ∧ w.lo < c ∧ c < w.hi) ∨
      (tileAt W c r = .leftCap w.one ∧ c = w.lo) ∨ (tileAt W c r = .rightCap ∧ c = w.hi) ∨
      (tileAt W c r = .port (decide (w.a < w.b)) w.neg ∧ c = w.col))) ∨
    (r = w.b ∧ ((tileAt W c r = .turn (decide (w.a < w.b)) true ∧ w.pos = 0 ∧ c = w.col) ∨
      (tileAt W c r = .turn (decide (w.a < w.b)) false ∧ w.pos = 2 ∧ c = w.col) ∨
      (tileAt W c r = .sum (decide (w.a < w.b)) w.ge ∧ w.pos = 1 ∧ c = w.col) ∨
      (tileAt W c r = .inv w.ge ∧ w.isSum = false ∧ c = w.mid) ∨
      (tileAt W c r = .straight .R ∧ w.pos = 0 ∧ w.col < c ∧ c < w.mid) ∨
      (tileAt W c r = .straight .L ∧ w.pos = 2 ∧ w.mid < c ∧ c < w.col))) ∨
    (c = w.col ∧ ((tileAt W c r = .straight .U ∧ w.a < r ∧ r < w.b) ∨
      (tileAt W c r = .straight .D ∧ w.b < r ∧ r < w.a))) := by
  by_cases h : ∃ w ∈ W, tileOf w c r ≠ .empty
  · obtain ⟨w, hw, h⟩ := h
    refine ⟨w, hw, ?_⟩
    have e := hG.extent w hw
    have p := hG.pos w hw
    rw [hG.tileAt_eq hw h]
    unfold tileOf at h ⊢
    by_cases h1 : r = w.a
    · rw [ite_eq_left h1] at h ⊢
      left
      split at h
      · next h2 => rw [ite_eq_left h2]; exact ⟨h1, by omega, by omega, .inr (.inr (.inr ⟨rfl, h2⟩))⟩
      · next h2 =>
        rw [ite_eq_right h2]
        split at h
        · next h3 => rw [ite_eq_left h3]; exact ⟨h1, by omega, by omega, .inr (.inl ⟨rfl, h3⟩)⟩
        · next h3 =>
          rw [ite_eq_right h3]
          split at h
          · next h4 => rw [ite_eq_left h4]; exact ⟨h1, by omega, by omega, .inr (.inr (.inl ⟨rfl, h4⟩))⟩
          · simp at h
    · rw [ite_eq_right h1] at h ⊢
      right
      by_cases h2 : r = w.b
      · rw [ite_eq_left h2] at h ⊢
        left
        refine ⟨h2, ?_⟩
        unfold conTile at h ⊢
        by_cases h3 : c = w.col
        · rw [ite_eq_left h3]
          rcases p with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
          · exact .inl ⟨by simp [p], p, h3⟩
          · exact .inr (.inr (.inl ⟨by simp [p], p, h3⟩))
          · exact .inr (.inl ⟨by simp [p], p, h3⟩)
        · rw [ite_eq_right h3] at h ⊢
          by_cases h4 : c = w.mid
          · rw [ite_eq_left h4] at h ⊢
            split at h
            · simp at h
            · next h5 => exact .inr (.inr (.inr (.inl ⟨by simp [h5], by simpa using h5, h4⟩)))
          · rw [ite_eq_right h4] at h ⊢
            split at h
            · next h5 =>
              rw [ite_eq_left h5]
              exact .inr (.inr (.inr (.inr (.inl ⟨rfl, by omega, h5⟩))))
            · next h5 =>
              rw [ite_eq_right h5]
              split at h
              · next h6 =>
                rw [ite_eq_left h6]
                exact .inr (.inr (.inr (.inr (.inr ⟨rfl, by omega, h6⟩))))
              · simp at h
      · rw [ite_eq_right h2] at h ⊢
        right
        split at h
        · next h3 =>
          rw [ite_eq_left h3]
          refine ⟨h3, ?_⟩
          split at h
          · next h4 => rw [ite_eq_left h4]; exact .inl ⟨rfl, h4⟩
          · next h4 =>
            rw [ite_eq_right h4]
            split at h
            · next h5 => rw [ite_eq_left h5]; exact .inr ⟨rfl, h5⟩
            · simp at h
        · simp at h
  · push Not at h
    have e := Good.tileAt_eq' (W := W) h
    split at e
    · next h1 =>
      obtain ⟨w, hw, h1, h2, h3⟩ := h1
      exact ⟨w, hw, .inl ⟨h1, h2.le, h3.le, .inl ⟨e, h2, h3⟩⟩⟩
    · exact absurd e hk

/-- The value of the wire of the constraint in row `r` with position `p`. -/
noncomputable def posVal (W : List Wire) (t : ℕ → ℝ) (r p : ℕ) : ℝ :=
  match W.find? fun w => decide (w.b = r ∧ w.pos = p) with
  | some w => sv t w
  | none => 0

open Classical in
/-- The values of a cell. -/
noncomputable def cellVal (W : List Wire) (t : ℕ → ℝ) (c r : ℕ) : Fin 3 → ℝ :=
  if ∃ w ∈ W, r = w.a ∧ w.lo ≤ c ∧ c ≤ w.hi then fun _ => t r
  else if ∃ w ∈ W, r = w.b ∧ c = w.mid then ![posVal W t r 0, posVal W t r 1, posVal W t r 2]
  else if ∃ w ∈ W, r = w.b ∧ w.pos = 0 ∧ w.col ≤ c ∧ c < w.mid then fun _ => posVal W t r 0
  else if ∃ w ∈ W, r = w.b ∧ w.pos = 2 ∧ w.mid < c ∧ c ≤ w.col then fun _ => posVal W t r 2
  else fun _ => match W.find? fun w => decide (w.col = c) with
    | some w => sv t w
    | none => 0

section Values

variable {W : List Wire} (hG : Good W) (t : ℕ → ℝ)

include hG

theorem posVal_eq {w : Wire} (hw : w ∈ W) : posVal W t w.b w.pos = sv t w := by
  unfold posVal
  have hs : (W.find? fun w' => decide (w'.b = w.b ∧ w'.pos = w.pos)).isSome := by
    rw [List.find?_isSome]; exact ⟨w, hw, by simp⟩
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 hs
  rw [hw']
  have h1 := List.find?_some hw'
  simp only [decide_eq_true_eq] at h1
  rw [hG.pos_inj w' (List.mem_of_find?_eq_some hw') w hw h1.1 h1.2]

omit hG in
theorem cellVal_var {w : Wire} (hw : w ∈ W) {c : ℕ} (h1 : w.lo ≤ c) (h2 : c ≤ w.hi) :
    cellVal W t c w.a = fun _ => t w.a := by
  unfold cellVal
  exact ite_eq_left ⟨w, hw, rfl, h1, h2⟩

theorem not_var {w : Wire} (hw : w ∈ W) (c : ℕ) : ¬ ∃ w' ∈ W, w.b = w'.a ∧ w'.lo ≤ c ∧ c ≤ w'.hi := by
  rintro ⟨w', hw', h, -⟩
  exact hG.rows w' hw' w hw h.symm

theorem cellVal_mid {w : Wire} (hw : w ∈ W) :
    cellVal W t w.mid w.b = ![posVal W t w.b 0, posVal W t w.b 1, posVal W t w.b 2] := by
  unfold cellVal
  rw [ite_eq_right (not_var hG hw _)]
  exact ite_eq_left ⟨w, hw, rfl, rfl⟩

theorem not_mid {w : Wire} (hw : w ∈ W) {c : ℕ} (hc : c ≠ w.mid) : ¬ ∃ w' ∈ W, w.b = w'.b ∧ c = w'.mid := by
  rintro ⟨w', hw', h, h'⟩
  exact hc (h'.trans (hG.con w' hw' w hw h.symm).1)

theorem cellVal_right {w : Wire} (hw : w ∈ W) (hp : w.pos = 0) {c : ℕ} (h1 : w.col ≤ c) (h2 : c < w.mid) :
    cellVal W t c w.b = fun _ => sv t w := by
  unfold cellVal
  rw [ite_eq_right (not_var hG hw _), ite_eq_right (not_mid hG hw h2.ne), ite_eq_left ⟨w, hw, rfl, hp, h1, h2⟩,
    ← hp, posVal_eq hG t hw]

theorem cellVal_left {w : Wire} (hw : w ∈ W) (hp : w.pos = 2) {c : ℕ} (h1 : w.mid < c) (h2 : c ≤ w.col) :
    cellVal W t c w.b = fun _ => sv t w := by
  unfold cellVal
  rw [ite_eq_right (not_var hG hw _), ite_eq_right (not_mid hG hw h1.ne'), ite_eq_right ?_,
    ite_eq_left ⟨w, hw, rfl, hp, h1, h2⟩, ← hp, posVal_eq hG t hw]
  rintro ⟨w', hw', h, -, -, h'⟩
  have := (hG.con w' hw' w hw h.symm).1
  omega

theorem not_con {w : Wire} (hw : w ∈ W) {r : ℕ} (hr : w.Passes r) {w' : Wire} (h : r = w'.b)
    {u u' : Wire} (hu : u ∈ W) (hu' : u' ∈ W) (e : u.b = w'.b) (e' : u'.b = w'.b) (p : u.pos = 0) (p' : u'.pos = 2)
    (h1 : u.col ≤ w.col) (h2 : w.col ≤ u'.col) : False := by
  subst h
  have := hG.pass_con w hw u hu u' hu' (e.symm ▸ hr) (e'.trans e.symm) p p'
  omega

theorem cellVal_pass {w : Wire} (hw : w ∈ W) {r : ℕ} (hr : w.Passes r) :
    cellVal W t w.col r = fun _ => sv t w := by
  unfold cellVal
  have n1 : ¬ ∃ w' ∈ W, r = w'.a ∧ w'.lo ≤ w.col ∧ w.col ≤ w'.hi := by
    rintro ⟨w', hw', rfl, h1, h2⟩
    have := hG.pass_var w hw w' hw' hr
    omega
  have n2 : ¬ ∃ w' ∈ W, r = w'.b ∧ w.col = w'.mid := by
    rintro ⟨w', hw', h, h'⟩
    obtain ⟨u, hu, u', hu', e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := hG.con_range hw'
    exact not_con hG hw hr h hu hu' e1 e2 e3 e4 (by omega) (by omega)
  have n3 : ¬ ∃ w' ∈ W, r = w'.b ∧ w'.pos = 0 ∧ w'.col ≤ w.col ∧ w.col < w'.mid := by
    rintro ⟨w', hw', h, h1, h2, h3⟩
    obtain ⟨u, hu, u', hu', e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := hG.con_range hw'
    exact not_con hG hw hr h hw' hu' rfl e2 h1 e4 h2 (by omega)
  have n4 : ¬ ∃ w' ∈ W, r = w'.b ∧ w'.pos = 2 ∧ w'.mid < w.col ∧ w.col ≤ w'.col := by
    rintro ⟨w', hw', h, h1, h2, h3⟩
    obtain ⟨u, hu, u', hu', e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := hG.con_range hw'
    exact not_con hG hw hr h hu hw' e1 rfl e3 h1 (by omega) h3
  rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, ite_eq_right n4]
  have hs : (W.find? fun w' => decide (w'.col = w.col)).isSome := by
    rw [List.find?_isSome]; exact ⟨w, hw, by simp⟩
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 hs
  have h1 := List.find?_some hw'
  simp only [decide_eq_true_eq] at h1
  rw [hw', hG.col_inj w' (List.mem_of_find?_eq_some hw') w hw h1]

/-- The wire arrives at its constraint. -/
theorem arrive_val {w : Wire} (hw : w ∈ W) {l : Lane} (hl : l = .U ∨ l = .D)
    (he : entersB (tileAt W w.col w.b) l = true) :
    inVal (tileAt W w.col w.b) (cellVal W t w.col w.b) l = sv t w := by
  rw [inVal_eq he]
  rcases hG.pos w hw with ⟨p, q⟩ | ⟨p, q, s⟩ | ⟨p, q⟩
  · rw [cellVal_right hG t hw p le_rfl q]
  · have h := cellVal_mid hG t hw
    rw [← q] at h
    rw [h, hG.at_sum hw p]
    have := posVal_eq hG t hw
    rw [p] at this
    rcases hl with rfl | rfl <;> simpa [inVar] using this
  · rw [cellVal_left hG t hw p q le_rfl]

theorem right_val {w : Wire} (hw : w ∈ W) (hp : w.pos = 0) {c : ℕ} (h1 : w.col ≤ c) (h2 : c ≤ w.mid)
    (he : entersB (tileAt W c w.b) .R = true) : inVal (tileAt W c w.b) (cellVal W t c w.b) .R = sv t w := by
  rw [inVal_eq he]
  rcases h2.lt_or_eq with h2 | rfl
  · rw [cellVal_right hG t hw hp h1 h2]
  · rw [cellVal_mid hG t hw]
    have := posVal_eq hG t hw
    rw [hp] at this
    cases tileAt W w.mid w.b <;> simpa [inVar] using this

theorem left_val {w : Wire} (hw : w ∈ W) (hp : w.pos = 2) {c : ℕ} (h1 : w.mid ≤ c) (h2 : c ≤ w.col)
    (he : entersB (tileAt W c w.b) .L = true) : inVal (tileAt W c w.b) (cellVal W t c w.b) .L = sv t w := by
  rw [inVal_eq he]
  rcases h1.lt_or_eq with h1 | rfl
  · rw [cellVal_left hG t hw hp h1 h2]
  · rw [cellVal_mid hG t hw]
    have := posVal_eq hG t hw
    rw [hp] at this
    obtain ⟨u, hu, u', hu', e1, e2, e3, e4, e5, e6, e7, e8, -⟩ := hG.con_range hw
    by_cases hs : w.isSum = true
    · obtain ⟨v, hv, v1, v2⟩ := hG.pos_ex w hw 1 (.inr (.inr ⟨rfl, hs⟩))
      have := hG.at_sum hv v2
      have q := hG.pos v hv
      have m := (hG.con v hv w hw v1).1
      rw [show v.col = w.mid by omega, v1] at this
      rw [this]
      simpa [inVar]
    · rw [hG.at_inv hw (by simpa using hs)]
      simpa [inVar]

end Values

/-- **A solution gives a placement.** -/
theorem placement_of_sat {W : List Wire} (hG : Good W) {C R : ℕ} {t : ℕ → ℝ} (ht : Sat W t) :
    layoutInstance W C R ∈ RealTriangularDoorPlacement := by
  have srange (w : Wire) : 0 ≤ sv t w ∧ sv t w ≤ 7 := by
    have := ht.range w.a
    unfold sv
    split <;> constructor <;> linarith
  have prange (r p : ℕ) : 0 ≤ posVal W t r p ∧ posVal W t r p ≤ 7 := by
    unfold posVal
    split
    · exact srange _
    · norm_num
  have vrange (c r : ℕ) (v : Fin 3) : 0 ≤ cellVal W t c r v ∧ cellVal W t c r v ≤ 7 := by
    unfold cellVal
    split
    · exact ht.range r
    · split
      · fin_cases v
        · exact prange r 0
        · exact prange r 1
        · exact prange r 2
      · split
        · exact prange r 0
        · split
          · exact prange r 2
          · simp only
            split
            · exact srange _
            · norm_num
  refine assemble_mem (grid_nodup C R) (T := fun z => cellVal W t z.1.toNat z.2.toNat) ?_ ?_ ?_ ?_
  · exact fun z _ v => vrange _ _ v
  · intro z hz f hf
    obtain ⟨c, hc, r, hr, rfl⟩ := mem_grid.1 hz
    simp only [gridKind, Int.toNat_natCast] at hf ⊢
    by_cases h0 : tileAt W c r = .empty
    · rw [h0] at hf; simp [side] at hf
    obtain ⟨w, hw, ⟨rfl, h1, h2, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := tile_cases W hG h0
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hf
      · simp [side] at hf
      · cases ho : w.one <;> rw [ho] at hf
        · simp [side] at hf
        · have := ht.one w hw ho
          rw [cellVal_var t hw h1 h2]
          simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> simp [Piece.evalForm, this]
      · simp [side] at hf
      · simp [side] at hf
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, hp, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hf
      · simp [side] at hf
      · simp [side] at hf
      · have q : w.col = w.mid ∧ w.isSum = true := by
          rcases hG.pos w hw with q | q | q
          · omega
          · exact q.2
          · omega
        obtain ⟨u, hu, u1, u2⟩ := hG.pos_ex w hw 0 (.inl rfl)
        obtain ⟨u', hu', u1', u2'⟩ := hG.pos_ex w hw 2 (.inr (.inl rfl))
        obtain ⟨m1, m2, m3⟩ := hG.con u hu w hw u1
        have key := ht.sum u hu w hw u' hu' u1.symm (u1'.trans u1.symm) u2 hp u2' (m2.trans q.2)
        have k0 := posVal_eq hG t hu
        have k1 := posVal_eq hG t hw
        have k2 := posVal_eq hG t hu'
        rw [u1, u2] at k0
        rw [hp] at k1
        rw [u1', u2'] at k2
        have := cellVal_mid hG t hw
        rw [← q.1, k0, k1, k2] at this
        rw [this]
        rw [m3] at key
        cases hg : w.ge <;> rw [hg] at hf key <;> simp [side] at hf <;> simp at key <;> subst hf <;>
          simp [Piece.evalForm] <;> linarith
      · simp [side] at hf
      · simp [side] at hf
      · simp [side] at hf
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hf <;> simp [side] at hf
  · intro z hz ge hk
    obtain ⟨c, hc, r, hr, rfl⟩ := mem_grid.1 hz
    simp only [gridKind, Int.toNat_natCast] at hk ⊢
    obtain ⟨w, hw, ⟨rfl, h1, h2, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := tile_cases W hG (by rw [hk]; simp)
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hk <;> simp at hk
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, hs, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hk <;> simp at hk
      subst hk
      obtain ⟨u, hu, u1, u2⟩ := hG.pos_ex w hw 0 (.inl rfl)
      obtain ⟨u', hu', u1', u2'⟩ := hG.pos_ex w hw 2 (.inr (.inl rfl))
      obtain ⟨m1, m2, m3⟩ := hG.con u hu w hw u1
      have key := ht.prod u hu u' hu' (u1'.trans u1.symm) u2 u2' (m2.trans hs)
      have k0 := posVal_eq hG t hu
      have k2 := posVal_eq hG t hu'
      rw [u1, u2] at k0
      rw [u1', u2'] at k2
      rw [cellVal_mid hG t hw, k0, k2]
      rw [m3] at key
      simpa using key
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hk <;> simp at hk
  · intro z hz l hz' h1 h2
    obtain ⟨c, hc, r, hr, rfl⟩ := mem_grid.1 hz
    obtain ⟨c', hc', r', hr', e⟩ := mem_grid.1 hz'
    rw [e] at h2 ⊢
    rw [leaves_iff] at h1
    rw [enters_iff] at h2
    simp only [gridKind, Int.toNat_natCast] at h1 h2 ⊢
    apply le_of_eq
    rw [outVal_eq h1]
    obtain ⟨w, hw, ⟨rfl, g1, g2, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := tile_cases W hG (fun h => by rw [h] at h1; simp [leavesB] at h1)
    · -- the row of a variable
      have ex := hG.extent w hw
      rw [cellVal_var t hw g1 g2]
      have same (hr : r' = w.a) (hc : w.lo ≤ c' ∧ c' ≤ w.hi) :
          t w.a = inVal (tileAt W c' r') (cellVal W t c' r') l := by
        subst hr
        rw [inVal_eq h2, cellVal_var t hw hc.1 hc.2]
      rcases h with ⟨h, h3, h4⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] at h1 ⊢
      · cases l <;> simp [leavesB] at h1 <;> simp [Lane.dir] at e <;>
          simpa [outNeg] using same (by omega) (by omega)
      · cases l <;> simp [leavesB] at h1 <;> simp [Lane.dir] at e <;>
          simpa [outNeg] using same (by omega) (by omega)
      · cases l <;> simp [leavesB] at h1 <;> simp [Lane.dir] at e <;>
          simpa [outNeg] using same (by omega) (by omega)
      · have hsv : (if w.neg = true then 7 - t w.a else t w.a) = sv t w := rfl
        cases l
        · simp [Lane.dir] at e
          simpa [outNeg] using same (by omega) (by omega)
        · simp [Lane.dir] at e
          simpa [outNeg] using same (by omega) (by omega)
        · have hab : w.a < w.b := by
            by_contra hab; simp [leavesB, hab] at h1
          simp [Lane.dir] at e
          obtain rfl : c' = w.col := by omega
          obtain rfl : r' = w.a + 1 := by omega
          simp only [outNeg]
          rcases (show w.a + 1 ≤ w.b from hab).lt_or_eq with hb | hb
          · rw [inVal_eq h2, cellVal_pass hG t hw (.inl ⟨by omega, hb⟩)]
            exact hsv
          · rw [hb] at h2 ⊢
            exact (arrive_val hG t hw (.inl rfl) h2).symm
        · have hab : w.b < w.a := by
            have := hG.rows w hw w hw
            by_contra hab; simp [leavesB, show w.a < w.b by omega] at h1
          simp [Lane.dir] at e
          obtain rfl : c' = w.col := by omega
          have hr : r' + 1 = w.a := by omega
          simp only [outNeg]
          rcases (show w.b ≤ r' by omega).lt_or_eq with hb | hb
          · rw [inVal_eq h2, cellVal_pass hG t hw (.inr ⟨hb, by omega⟩)]
            exact hsv
          · rw [← hb] at h2 ⊢
            exact (arrive_val hG t hw (.inr rfl) h2).symm
    · -- the row of a constraint
      have p := hG.pos w hw
      rcases h with ⟨h, h3, rfl⟩ | ⟨h, h3, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h3, h4, h5⟩ | ⟨h, h3, h4, h5⟩ <;> rw [h] at h1 ⊢
      · rw [cellVal_right hG t hw h3 le_rfl (by omega)]
        cases l <;> simp [leavesB] at h1
        simp [Lane.dir] at e
        obtain rfl : r' = w.b := by omega
        simpa [outNeg] using (right_val hG t hw h3 (by omega) (by omega) h2).symm
      · rw [cellVal_left hG t hw h3 (by omega) le_rfl]
        cases l <;> simp [leavesB] at h1
        simp [Lane.dir] at e
        obtain rfl : r' = w.b := by omega
        simpa [outNeg] using (left_val hG t hw h3 (by omega) (by omega) h2).symm
      · simp [leavesB] at h1
      · simp [leavesB] at h1
      · rw [cellVal_right hG t hw h3 h4.le h5]
        cases l <;> simp [leavesB] at h1
        simp [Lane.dir] at e
        obtain rfl : r' = w.b := by omega
        simpa [outNeg] using (right_val hG t hw h3 (by omega) (by omega) h2).symm
      · rw [cellVal_left hG t hw h3 h4 h5.le]
        cases l <;> simp [leavesB] at h1
        simp [Lane.dir] at e
        obtain rfl : r' = w.b := by omega
        simpa [outNeg] using (left_val hG t hw h3 (by omega) (by omega) h2).symm
    · -- between the rows
      rcases h with ⟨h, h3, h4⟩ | ⟨h, h3, h4⟩ <;> rw [h] at h1 ⊢
      · rw [cellVal_pass hG t hw (.inl ⟨h3, h4⟩)]
        cases l <;> simp [leavesB] at h1
        simp [Lane.dir] at e
        obtain rfl : c' = w.col := by omega
        obtain rfl : r' = r + 1 := by omega
        simp only [outNeg, Bool.false_eq_true, ite_false]
        rcases (show r + 1 ≤ w.b from h4).lt_or_eq with hb | hb
        · rw [inVal_eq h2, cellVal_pass hG t hw (.inl ⟨by omega, hb⟩)]
        · rw [hb] at h2 ⊢
          exact (arrive_val hG t hw (.inl rfl) h2).symm
      · rw [cellVal_pass hG t hw (.inr ⟨h3, h4⟩)]
        cases l <;> simp [leavesB] at h1
        simp [Lane.dir] at e
        obtain rfl : c' = w.col := by omega
        simp only [outNeg, Bool.false_eq_true, ite_false]
        rcases (show w.b ≤ r' by omega).lt_or_eq with hb | hb
        · rw [inVal_eq h2, cellVal_pass hG t hw (.inr ⟨hb, by omega⟩)]
        · rw [← hb] at h2 ⊢
          exact (arrive_val hG t hw (.inr rfl) h2).symm

/-- **The layout is correct.** -/
theorem layout_iff {W : List Wire} (hG : Good W) {C R : ℕ} (hB : Bounded W C R) :
    layoutInstance W C R ∈ RealTriangularDoorPlacement ↔ ∃ t, Sat W t :=
  ⟨exists_sat hG hB, fun ⟨_, ht⟩ => placement_of_sat hG ht⟩

end Doors.Real
