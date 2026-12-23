import Doors.ETR.GridSem

/-!
# The planar half

A list of atoms becomes a grid: row `w` carries variable `w`, the three columns `3i, 3i + 1, 3i + 2` carry the
arguments of atom `i` up to the top row, where its constraint sits between two turns.
-/

namespace Doors.ETR.StageB

open Doors Doors.ETR

/-- All variables of the atoms are below `n`. -/
def Bounded (n : ℕ) (A : List Atom) : Prop := ∀ a ∈ A, a.2.1 < n ∧ a.2.2.1 < n ∧ a.2.2.2 < n

/-- The atom of column `e`. -/
def atomOf (A : List Atom) (e : ℕ) : Atom := A.getD (e / 3) (0, 0, 0, 0)

/-- The variable carried by column `e`. -/
def colVar (A : List Atom) (e : ℕ) : ℕ :=
  if e % 3 = 0 then (atomOf A e).2.1 else if e % 3 = 1 then (atomOf A e).2.2.1 else (atomOf A e).2.2.2

/-- The kind of the tile in column `e` and row `w`, with `n` variable rows. -/
def kindOf (n : ℕ) (A : List Atom) (e w : ℕ) : TK :=
  if w < n then (if colVar A e = w then .tap else .cross)
  else if e % 3 = 0 then .turnR else if e % 3 = 2 then .turnL
  else match (atomOf A e).1 with
    | 0 => .mid0 | 1 => .mid1 | 2 => .mid2 | 3 => .mid3 | _ => .mid4

/-- A drawn ETR-INV* instance for a list of atoms with variables below `n`. -/
def stageBn (n : ℕ) (A : List Atom) : DrawnETRInv := drawn (n + 1) (3 * A.length) (kindOf n A)

theorem atomOf_mem {A : List Atom} {e : ℕ} (he : e < 3 * A.length) : atomOf A e ∈ A := by
  rw [atomOf, List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

theorem colVar_lt {n : ℕ} {A : List Atom} (hb : Bounded n A) {e : ℕ} (he : e < 3 * A.length) : colVar A e < n := by
  obtain ⟨a1, a2, a3⟩ := hb _ (atomOf_mem he)
  unfold colVar; split_ifs <;> assumption

/-- The atom of a mid tile holds on its left, bottom and right corner. -/
theorem holds_mid {a : Atom} {l b r t : ℝ} {x : ℕ → ℝ} (hl : l = x a.2.1)
    (hb : b = x a.2.2.1) (hr : r = x a.2.2.2) :
    (match a.1 with | 0 => TK.mid0 | 1 => .mid1 | 2 => .mid2 | 3 => .mid3 | _ => .mid4).rel l b r t ↔
      Atom.Holds x a := by
  obtain ⟨k, a0, a1, a2⟩ := a
  dsimp only at hl hb hr ⊢
  subst hl hb hr
  rcases k with _ | _ | _ | _ | k <;> simp [TK.rel, Atom.Holds, corner]

section

variable {n : ℕ} {A : List Atom}

/-- **Soundness of the planar half.** -/
theorem stageBn_sound (hbd : Bounded n A) (h : stageBn n A ∈ DrawnPlanarETRInv) : ∃ x : ℕ → ℝ, AllHold x A := by
  obtain ⟨-, -, v, hv⟩ := h
  set R := n + 1
  set C := 3 * A.length
  have g := fun {e w : ℕ} (he : e < C) (hw : w < R) => grid_sound (R := R) (C := C) (K := kindOf n A) hv he hw
  let x : ℕ → ℝ := fun u => v (num R 0 u 0)
  -- rows
  have row : ∀ w < n, ∀ e ≤ C, v (num R e w 0) = x w := by
    intro w hw e he
    induction e with
    | zero => rfl
    | succ e ih =>
      have t := g (e := e) (by omega) (show w < R by omega)
      rw [← ih (by omega)]
      unfold kindOf at t
      rw [ite_eq_left hw] at t
      split at t
      · exact t.1
      · exact t.1
  -- columns
  have col : ∀ e < C, ∀ d, colVar A e + 1 + d ≤ n → v (num R e (colVar A e + 1 + d) 1) = x (colVar A e) := by
    intro e he d
    have hu := colVar_lt hbd he
    induction d with
    | zero =>
      intro _
      have t := g (e := e) (w := colVar A e) he (by omega)
      unfold kindOf at t
      rw [ite_eq_left hu, ite_eq_left rfl] at t
      rw [Nat.add_zero, t.2, row _ hu _ he.le]
    | succ d ih =>
      intro hd
      have t := g (e := e) (w := colVar A e + 1 + d) he (by omega)
      unfold kindOf at t
      rw [ite_eq_left (by omega), ite_eq_right (by omega)] at t
      rw [show colVar A e + 1 + (d + 1) = colVar A e + 1 + d + 1 by ring, t.2, ih (by omega)]
  have top : ∀ e < C, v (num R e n 1) = x (colVar A e) := by
    intro e he
    have := col e he (n - colVar A e - 1) (by have := colVar_lt hbd he; omega)
    rwa [show colVar A e + 1 + (n - colVar A e - 1) = n by have := colVar_lt hbd he; omega] at this
  refine ⟨x, fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  have ae : ∀ p < 3, atomOf A (3 * i + p) = A[i] := by
    intro p hp
    rw [atomOf, show (3 * i + p) / 3 = i by omega, List.getD_eq_getElem _ _ hi]
  have cv : ∀ p < 3, colVar A (3 * i + p) =
      if p = 0 then A[i].2.1 else if p = 1 then A[i].2.2.1 else A[i].2.2.2 := by
    intro p hp
    rw [colVar, ae p hp, show (3 * i + p) % 3 = p by omega]
  have t0 := g (e := 3 * i) (w := n) (by omega) (by omega)
  have t1 := g (e := 3 * i + 1) (w := n) (by omega) (by omega)
  have t2 := g (e := 3 * i + 2) (w := n) (by omega) (by omega)
  unfold kindOf at t0 t1 t2
  rw [ite_eq_right (lt_irrefl _), ite_eq_left (by omega)] at t0
  rw [ite_eq_right (lt_irrefl _), ite_eq_right (by omega), ite_eq_right (by omega)] at t1
  rw [ite_eq_right (lt_irrefl _), ite_eq_right (by omega), ite_eq_left (by omega)] at t2
  simp only [TK.rel] at t0 t2
  have e0 := top (3 * i) (by omega)
  have e1 := top (3 * i + 1) (by omega)
  have e2 := top (3 * i + 2) (by omega)
  have c0 : colVar A (3 * i) = A[i].2.1 := by simpa using cv 0 (by omega)
  have c1 : colVar A (3 * i + 1) = A[i].2.2.1 := by simpa using cv 1 (by omega)
  have c2 : colVar A (3 * i + 2) = A[i].2.2.2 := by simpa using cv 2 (by omega)
  rw [c0] at e0
  rw [c1] at e1
  rw [c2] at e2
  rw [ae 1 (by omega)] at t1
  refine (holds_mid ?_ ?_ ?_).1 t1
  · rw [t0, e0]
  · exact e1
  · rw [show 3 * i + 1 + 1 = 3 * i + 2 by ring, t2, e2]

/-- The value of the left corner of a tile. -/
def hVal (n : ℕ) (A : List Atom) (x : ℕ → ℝ) (e w : ℕ) : ℝ :=
  if w < n then x w
  else if w = n ∧ e % 3 = 1 then x (atomOf A e).2.1
  else if w = n ∧ e % 3 = 2 then x (atomOf A e).2.2.2
  else 1

/-- The value of the bottom corner of a tile. -/
def bVal (n : ℕ) (A : List Atom) (x : ℕ → ℝ) (e w : ℕ) : ℝ :=
  if e < 3 * A.length ∧ colVar A e < w ∧ w ≤ n then x (colVar A e) else 1

theorem atomOf_succ {A : List Atom} {e : ℕ} (h : e % 3 ≠ 2) : atomOf A (e + 1) = atomOf A e := by
  rw [atomOf, atomOf, show (e + 1) / 3 = e / 3 by omega]

/-- **Completeness of the planar half.** -/
theorem stageBn_complete (hbd : Bounded n A) {x : ℕ → ℝ} (hx : ∀ i, InRange (x i)) (h : AllHold x A) :
    stageBn n A ∈ DrawnPlanarETRInv := by
  have one : InRange 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨system_valid, dg_isVisibilityDrawing, _, grid_complete (H := hVal n A x) (B := bVal n A x) ?_ ?_ ?_⟩
  · intro e w; unfold hVal; split_ifs <;> first | exact hx _ | exact one
  · intro e w; unfold bVal; split_ifs <;> first | exact hx _ | exact one
  intro e he w hw
  have hcv := colVar_lt hbd he
  unfold kindOf
  by_cases hwn : w < n
  · rw [ite_eq_left hwn]
    split
    · rename_i hu
      simp only [TK.rel, hVal, bVal, ite_eq_left hwn]
      refine ⟨trivial, ?_⟩
      rw [ite_eq_left ⟨he, by omega, by omega⟩, hu]
    · rename_i hu
      simp only [TK.rel, hVal, bVal, ite_eq_left hwn]
      refine ⟨trivial, ?_⟩
      by_cases hl : colVar A e < w
      · rw [ite_eq_left ⟨he, by omega, by omega⟩, ite_eq_left ⟨he, hl, by omega⟩]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have hwe : n = w := by omega
    subst hwe
    rw [ite_eq_right (lt_irrefl _)]
    have hb : bVal n A x e n = x (colVar A e) := by
      rw [bVal, ite_eq_left ⟨he, hcv, le_rfl⟩]
    split
    · rename_i h0
      simp only [TK.rel, hb, hVal, lt_irrefl, ite_false, true_and]
      rw [ite_eq_left (by omega), atomOf_succ (by omega), colVar, ite_eq_left h0]
    · split
      · rename_i h0 h2
        simp only [TK.rel, hb, hVal, lt_irrefl, ite_false, true_and]
        rw [ite_eq_right (by omega), ite_eq_left h2, colVar, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rename_i h0 h2
        refine (holds_mid ?_ ?_ ?_).2 (h _ (atomOf_mem he))
        · simp only [hVal, lt_irrefl, ite_false, true_and]; rw [ite_eq_left (by omega)]
        · rw [hb, colVar, ite_eq_right h0, ite_eq_left (by omega)]
        · simp only [hVal, lt_irrefl, ite_false, true_and]
          rw [ite_eq_right (by omega), ite_eq_left (by omega), atomOf_succ (by omega)]

end

/-! ### Renaming the variables

The grid has one row per variable. To keep it small, the variables that occur are first renamed to
`0, 1, …`, in order of appearance.
-/

/-- The variables that occur, without repetitions. -/
def vs (A : List Atom) : List ℕ := (A.flatMap Atom.vars).dedup

/-- An atom with renamed variables. -/
def ren (V : List ℕ) (a : Atom) : Atom := (a.1, V.idxOf a.2.1, V.idxOf a.2.2.1, V.idxOf a.2.2.2)

/-- **The planar half**: a drawn ETR-INV* instance for a list of atoms. -/
def stageB (A : List Atom) : DrawnETRInv := stageBn (vs A).length (A.map (ren (vs A)))

theorem holds_ren (V : List ℕ) (x : ℕ → ℝ) (a : Atom) : (ren V a).Holds x ↔ a.Holds fun u => x (V.idxOf u) := by
  obtain ⟨t, a0, a1, a2⟩ := a
  rfl

theorem mem_vs {A : List Atom} {a : Atom} (ha : a ∈ A) {u : ℕ} (hu : u ∈ a.vars) : u ∈ vs A :=
  List.mem_dedup.2 (List.mem_flatMap.2 ⟨a, ha, hu⟩)

theorem bounded_ren (A : List Atom) : Bounded (vs A).length (A.map (ren (vs A))) := by
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  refine ⟨?_, ?_, ?_⟩ <;> exact List.idxOf_lt_length_iff.2 (mem_vs ha (by simp [Atom.vars]))

/-- **Soundness of the planar half.** -/
theorem stageB_sound {A : List Atom} (h : stageB A ∈ DrawnPlanarETRInv) : ∃ x : ℕ → ℝ, AllHold x A := by
  obtain ⟨x, hx⟩ := stageBn_sound (bounded_ren A) h
  exact ⟨fun u => x ((vs A).idxOf u), fun a ha => (holds_ren _ _ _).1 (hx _ (List.mem_map_of_mem ha))⟩

/-- **Completeness of the planar half.** -/
theorem stageB_complete {A : List Atom} {v : ℕ → ℝ} (hv : ∀ i, InRange (v i)) (h : AllHold v A) :
    stageB A ∈ DrawnPlanarETRInv := by
  refine stageBn_complete (bounded_ren A) (x := fun k => v ((vs A).getD k 0)) (fun _ => hv _) ?_
  intro a' ha'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
  rw [holds_ren]
  refine (Atom.holds_congr fun u hu => ?_).2 (h a ha)
  have hm := mem_vs ha hu
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hm), List.getElem_idxOf]

end Doors.ETR.StageB
