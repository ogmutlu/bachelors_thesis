import Doors.Hypotheses

/-!
# Constraints of ETR-INV*, one at a time

An `Atom` is one constraint of ETR-INV*. Lists of atoms are the common language of the two halves of the
proof that Planar-ETR-INV* is `∃ℝ`-hard: the arithmetic half produces atoms, the planar half draws them.
-/

namespace Doors.ETR

/-- One constraint of ETR-INV*, as a tag and three variables: `(0, a, _, _)` is `a = 1`, `(1, a, b, c)` is
`a + b ≤ c`, `(2, a, b, c)` is `a + b ≥ c`, `(3, a, b, _)` is `a * b ≤ 1` and every other tag is `a * b ≥ 1`. Tuples
of numbers keep the polynomial-time proofs simple. -/
abbrev Atom := ℕ × ℕ × ℕ × ℕ

namespace Atom

/-- `a = 1`. -/
def one (a : ℕ) : Atom := (0, a, a, a)
/-- `a + b ≤ c`. -/
def addLe (a b c : ℕ) : Atom := (1, a, b, c)
/-- `a + b ≥ c`. -/
def addGe (a b c : ℕ) : Atom := (2, a, b, c)
/-- `a * b ≤ 1`. -/
def mulLe (a b : ℕ) : Atom := (3, a, b, b)
/-- `a * b ≥ 1`. -/
def mulGe (a b : ℕ) : Atom := (4, a, b, b)

/-- The atom holds for the values `v`. -/
def Holds (v : ℕ → ℝ) (x : Atom) : Prop :=
  match x.1 with
  | 0 => v x.2.1 = 1
  | 1 => v x.2.1 + v x.2.2.1 ≤ v x.2.2.2
  | 2 => v x.2.2.2 ≤ v x.2.1 + v x.2.2.1
  | 3 => v x.2.1 * v x.2.2.1 ≤ 1
  | _ => 1 ≤ v x.2.1 * v x.2.2.1

@[simp] theorem holds_one {v : ℕ → ℝ} {a : ℕ} : (one a).Holds v ↔ v a = 1 := Iff.rfl
@[simp] theorem holds_addLe {v : ℕ → ℝ} {a b c : ℕ} : (addLe a b c).Holds v ↔ v a + v b ≤ v c := Iff.rfl
@[simp] theorem holds_addGe {v : ℕ → ℝ} {a b c : ℕ} : (addGe a b c).Holds v ↔ v c ≤ v a + v b := Iff.rfl
@[simp] theorem holds_mulLe {v : ℕ → ℝ} {a b : ℕ} : (mulLe a b).Holds v ↔ v a * v b ≤ 1 := Iff.rfl
@[simp] theorem holds_mulGe {v : ℕ → ℝ} {a b : ℕ} : (mulGe a b).Holds v ↔ 1 ≤ v a * v b := Iff.rfl

/-- The three variables of the atom. -/
def vars (x : Atom) : List ℕ := [x.2.1, x.2.2.1, x.2.2.2]

/-- Only the values of the variables matter. -/
theorem holds_congr {v w : ℕ → ℝ} {x : Atom} (h : ∀ i ∈ x.vars, v i = w i) : x.Holds v ↔ x.Holds w := by
  obtain ⟨t, a, b, c⟩ := x
  simp only [vars, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨ha, hb, hc⟩ := h
  simp only [Holds, ha, hb, hc]

end Atom

/-- All atoms of a list hold. -/
def AllHold (v : ℕ → ℝ) (l : List Atom) : Prop := ∀ x ∈ l, x.Holds v

@[simp] theorem allHold_nil (v : ℕ → ℝ) : AllHold v [] := by simp [AllHold]

@[simp] theorem allHold_append {v : ℕ → ℝ} {l l' : List Atom} :
    AllHold v (l ++ l') ↔ AllHold v l ∧ AllHold v l' := by
  simp only [AllHold, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

@[simp] theorem allHold_cons {v : ℕ → ℝ} {x : Atom} {l : List Atom} :
    AllHold v (x :: l) ↔ x.Holds v ∧ AllHold v l := by
  simp [AllHold]

theorem allHold_flatMap {α : Type} {v : ℕ → ℝ} {l : List α} {f : α → List Atom} :
    AllHold v (l.flatMap f) ↔ ∀ a ∈ l, AllHold v (f a) := by
  simp only [AllHold, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

/-- `a + b = c`. -/
def eqAdd (a b c : ℕ) : List Atom := [.addLe a b c, .addGe a b c]

/-- `a * b = 1`. -/
def inv (a b : ℕ) : List Atom := [.mulLe a b, .mulGe a b]

@[simp] theorem allHold_eqAdd {v : ℕ → ℝ} {a b c : ℕ} : AllHold v (eqAdd a b c) ↔ v a + v b = v c := by
  simp only [eqAdd, allHold_cons, allHold_nil, Atom.holds_addLe, Atom.holds_addGe, and_true]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

@[simp] theorem allHold_inv {v : ℕ → ℝ} {a b : ℕ} : AllHold v (inv a b) ↔ v a * v b = 1 := by
  simp only [inv, allHold_cons, allHold_nil, Atom.holds_mulLe, Atom.holds_mulGe, and_true]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-! ### Constants

The constants live at the variables `0` to `7`. -/

/-- The atoms that fix the constants `1, 1/2, 3/2, 3/4, 7/4, 7/8, 15/8, 15/16`. -/
def constAtoms : List Atom :=
  .one 0 :: eqAdd 1 1 0 ++ eqAdd 0 1 2 ++ eqAdd 3 3 2 ++ eqAdd 0 3 4 ++ eqAdd 5 5 4 ++ eqAdd 5 0 6 ++ eqAdd 7 7 6

/-- The constants have their values. -/
def Consts (v : ℕ → ℝ) : Prop :=
  v 0 = 1 ∧ v 1 = 1 / 2 ∧ v 2 = 3 / 2 ∧ v 3 = 3 / 4 ∧ v 4 = 7 / 4 ∧ v 5 = 7 / 8 ∧ v 6 = 15 / 8 ∧ v 7 = 15 / 16

theorem consts_of_allHold {v : ℕ → ℝ} (h : AllHold v constAtoms) : Consts v := by
  simp only [constAtoms, allHold_cons, allHold_append, allHold_eqAdd, Atom.holds_one, and_assoc] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem allHold_constAtoms {v : ℕ → ℝ} (h : Consts v) : AllHold v constAtoms := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [constAtoms, allHold_cons, allHold_append, allHold_eqAdd, Atom.holds_one, and_assoc]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  norm_num

end Doors.ETR
