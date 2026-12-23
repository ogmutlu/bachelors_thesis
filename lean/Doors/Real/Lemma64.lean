import Doors.Real.PolySystem
import Doors.Real.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# RealTriangularDoorPlacement is in `∃ℝ` (thesis, Lemma 6.4)

Every triangle has two real unknowns: the two shifts, or the cosine and the sine of the angle. The
corners are linear in them. Two triangles are kept apart by a separating line, which gives three more
unknowns for every pair. (The predicate `InteriorDisjoint` of the thesis accepts two equal triangles.)
-/

namespace Doors.Real

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Triangles with two unknowns -/

/-- Twice a coordinate, as a linear function `α + β u + γ w` of the unknowns. -/
abbrev Form := (ℤ × ℤ) × ℤ

/-- Twice a corner. -/
abbrev Corner := Form × Form

/-- The corners of a triangle; whether it is shifted; the maximal shifts. -/
abbrev Item := (Corner × Corner × Corner) × Bool × (ℕ × ℕ)

/-- The coordinate. -/
noncomputable def Form.val (f : Form) (u w : ℝ) : ℝ := (f.1.1 + f.1.2 * u + f.2 * w) / 2

/-- The corner. -/
noncomputable def Corner.val (c : Corner) (u w : ℝ) : Plane := (Form.val c.1 u w, Form.val c.2 u w)

/-- The corners. -/
noncomputable def Item.corners (t : Item) (u w : ℝ) : Plane × Plane × Plane :=
  (Corner.val t.1.1 u w, Corner.val t.1.2.1 u w, Corner.val t.1.2.2 u w)

/-- The allowed values of the unknowns. -/
def Item.Allowed (t : Item) (u w : ℝ) : Prop :=
  if t.2.1 = true then (0 ≤ u ∧ u ≤ t.2.2.1) ∧ 0 ≤ w ∧ w ≤ t.2.2.2 else u ^ 2 + w ^ 2 = 1

/-- A corner after a shift. -/
def shiftCorner (z : ℤ × ℤ) : Corner := (((2 * z.1, 2), 0), ((2 * z.2, 0), 2))

/-- A corner after a rotation around `m / 2`. -/
def rotCorner (m z : ℤ × ℤ) : Corner :=
  (((m.1, 2 * z.1 - m.1), m.2 - 2 * z.2), ((m.2, 2 * z.2 - m.2), 2 * z.1 - m.1))

/-- A triangle that may be shifted. -/
def shiftItem (t : Triangle × (ℕ × ℕ)) : Item :=
  ((shiftCorner t.1.apex, shiftCorner t.1.p, shiftCorner t.1.q), true, t.2)

/-- A triangle that may be rotated. -/
def rotItem (t : Triangle) : Item :=
  let m := (t.p.1 + t.q.1, t.p.2 + t.q.2)
  ((rotCorner m t.apex, rotCorner m t.p, rotCorner m t.q), false, (0, 0))

/-- All triangles. -/
def itemsOf (I : Instance) : List Item := I.shiftable.map shiftItem ++ I.rotatable.map rotItem

/-! ### The inequalities -/

/-- The conditions on the unknowns `2 i` and `2 i + 1` of a triangle. -/
def itemPolys (t : Item) (i : ℕ) : List Poly :=
  if t.2.1 = true then [[(1, [2 * i])], [((t.2.2.1 : ℤ), []), (-1, [2 * i])],
    [(1, [2 * i + 1])], [((t.2.2.2 : ℤ), []), (-1, [2 * i + 1])]]
  else [[(1, [2 * i, 2 * i]), (1, [2 * i + 1, 2 * i + 1]), (-1, [])],
    [(-1, [2 * i, 2 * i]), (-1, [2 * i + 1, 2 * i + 1]), (1, [])]]

/-- The product of the unknown `a` and a coordinate, with a sign. -/
def formPoly (s : ℤ) (a : ℕ) (f : Form) (i : ℕ) : Poly :=
  [(s * f.1.1, [a]), (s * f.1.2, [a, 2 * i]), (s * f.2, [a, 2 * i + 1])]

/-- A corner lies on one side of the line with the unknowns `a`, `a + 1`, `a + 2`. -/
def sidePoly (s : ℤ) (a : ℕ) (i : ℕ) (c : Corner) : Poly :=
  formPoly s a c.1 i ++ (formPoly s (a + 1) c.2 i ++ [(-s, [a + 2])])

/-- All corners lie on one side of a line. -/
def sidePolys (s : ℤ) (a : ℕ) (x : Item × ℕ) : List Poly :=
  [sidePoly s a x.2 x.1.1.1, sidePoly s a x.2 x.1.1.2.1, sidePoly s a x.2 x.1.1.2.2]

/-- A line separates two triangles. -/
def pairPolys (a : ℕ) (x y : Item × ℕ) : List Poly :=
  [(1, [a, a]), (1, [a + 1, a + 1]), (-1, [])] :: (sidePolys 1 a x ++ sidePolys (-1) a y)

/-- The system for a numbered list of `N` triangles. -/
def systemOf (N : ℕ) (T : List (Item × ℕ)) : List Poly :=
  (T.flatMap fun x => itemPolys x.1 x.2) ++ T.flatMap fun x => T.flatMap fun y =>
    if x.2 < y.2 then pairPolys (2 * N + 3 * (x.2 * N + y.2)) x y else []

/-- A line separates the corners of two triangles. -/
def Separated (t t' : Plane × Plane × Plane) : Prop :=
  ∃ a b c : ℝ, 1 ≤ a ^ 2 + b ^ 2 ∧
    (∀ p ∈ ({t.1, t.2.1, t.2.2} : Set Plane), c ≤ a * p.1 + b * p.2) ∧
    ∀ p ∈ ({t'.1, t'.2.1, t'.2.2} : Set Plane), a * p.1 + b * p.2 ≤ c

theorem Separated.symm {t t' : Plane × Plane × Plane} (h : Separated t t') : Separated t' t := by
  obtain ⟨a, b, c, h0, h1, h2⟩ := h
  exact ⟨-a, -b, -c, by linarith, fun p hp => by linarith [h2 p hp], fun p hp => by linarith [h1 p hp]⟩

theorem itemPolys_iff {t : Item} {i : ℕ} {x : ℕ → ℝ} :
    (∀ p ∈ itemPolys t i, 0 ≤ p.eval x) ↔ t.Allowed (x (2 * i)) (x (2 * i + 1)) := by
  unfold itemPolys Item.Allowed
  split
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Poly.eval,
      evalMono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Poly.eval,
      evalMono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩; nlinarith
    · intro h; constructor <;> nlinarith

theorem eval_sidePoly {s : ℤ} {a i : ℕ} {c : Corner} {x : ℕ → ℝ} :
    (sidePoly s a i c).eval x = s * (2 * (x a * (Corner.val c (x (2 * i)) (x (2 * i + 1))).1 +
      x (a + 1) * (Corner.val c (x (2 * i)) (x (2 * i + 1))).2) - x (a + 2)) := by
  simp only [sidePoly, formPoly, Poly.eval, evalMono, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, Corner.val, Form.val]
  push_cast
  ring

theorem pairPolys_iff {a : ℕ} {t t' : Item} {i j : ℕ} {x : ℕ → ℝ} :
    (∀ p ∈ pairPolys a (t, i) (t', j), 0 ≤ p.eval x) ↔ 1 ≤ x a ^ 2 + x (a + 1) ^ 2 ∧
      (∀ p ∈ ({(t.corners (x (2 * i)) (x (2 * i + 1))).1, (t.corners (x (2 * i)) (x (2 * i + 1))).2.1,
        (t.corners (x (2 * i)) (x (2 * i + 1))).2.2} : Set Plane),
        x (a + 2) / 2 ≤ x a * p.1 + x (a + 1) * p.2) ∧
      ∀ p ∈ ({(t'.corners (x (2 * j)) (x (2 * j + 1))).1, (t'.corners (x (2 * j)) (x (2 * j + 1))).2.1,
        (t'.corners (x (2 * j)) (x (2 * j + 1))).2.2} : Set Plane),
        x a * p.1 + x (a + 1) * p.2 ≤ x (a + 2) / 2 := by
  have e0 : Poly.eval x [(1, [a, a]), (1, [a + 1, a + 1]), (-1, [])] = x a ^ 2 + x (a + 1) ^ 2 - 1 := by
    simp only [Poly.eval, evalMono, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
      List.prod_nil]
    push_cast; ring
  simp only [pairPolys, sidePolys, List.forall_mem_cons, List.cons_append, List.nil_append, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, e0, eval_sidePoly, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Item.corners]
  push_cast
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    exact ⟨by linarith, ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, ⟨h1, h2, h3⟩, h4, h5, h6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **The system is solvable if and only if the triangles can be separated.** -/
theorem systemOf_iff {T : List Item} : systemOf T.length T.zipIdx ∈ PolySystem ↔
    ∃ U W : ℕ → ℝ, (∀ (i : ℕ) (t : Item), T[i]? = some t → t.Allowed (U i) (W i)) ∧
      ∀ (i j : ℕ) (t t' : Item), i < j → T[i]? = some t → T[j]? = some t' →
        Separated (t.corners (U i) (W i)) (t'.corners (U j) (W j)) := by
  set N := T.length with hN
  have lt {i : ℕ} {t : Item} (h : T[i]? = some t) : i < N := (List.getElem?_eq_some_iff.1 h).1
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x (2 * i), fun i => x (2 * i + 1), fun i t hi => ?_, fun i j t t' hij hi hj => ?_⟩
    · refine itemPolys_iff.1 fun p hp => hx p (List.mem_append_left _ ?_)
      exact List.mem_flatMap.2 ⟨(t, i), List.mem_zipIdx_iff_getElem?.2 hi, hp⟩
    · refine ⟨_, _, _, pairPolys_iff.1 fun p (hp : p ∈ pairPolys (2 * N + 3 * (i * N + j)) (t, i) (t', j)) =>
        hx p (List.mem_append_right _ ?_)⟩
      refine List.mem_flatMap.2 ⟨(t, i), List.mem_zipIdx_iff_getElem?.2 hi,
        List.mem_flatMap.2 ⟨(t', j), List.mem_zipIdx_iff_getElem?.2 hj, ?_⟩⟩
      simp only [hij, ite_true]
      exact hp
  · rintro ⟨U, W, h1, h2⟩
    have h2' : ∀ i j : ℕ, ∃ l : ℝ × ℝ × ℝ, ∀ t t' : Item, i < j → T[i]? = some t → T[j]? = some t' →
        1 ≤ l.1 ^ 2 + l.2.1 ^ 2 ∧
          (∀ p ∈ ({(t.corners (U i) (W i)).1, (t.corners (U i) (W i)).2.1,
            (t.corners (U i) (W i)).2.2} : Set Plane), l.2.2 ≤ l.1 * p.1 + l.2.1 * p.2) ∧
          ∀ p ∈ ({(t'.corners (U j) (W j)).1, (t'.corners (U j) (W j)).2.1,
            (t'.corners (U j) (W j)).2.2} : Set Plane), l.1 * p.1 + l.2.1 * p.2 ≤ l.2.2 := by
      intro i j
      by_cases h : ∃ t t', i < j ∧ T[i]? = some t ∧ T[j]? = some t'
      · obtain ⟨t, t', hij, hi, hj⟩ := h
        obtain ⟨a, b, c, h⟩ := h2 i j t t' hij hi hj
        refine ⟨(a, b, c), fun s s' _ hs hs' => ?_⟩
        obtain rfl := Option.some.inj (hi.symm.trans hs)
        obtain rfl := Option.some.inj (hj.symm.trans hs')
        exact h
      · exact ⟨(0, 0, 0), fun t t' h1 h2 h3 => absurd ⟨t, t', h1, h2, h3⟩ h⟩
    choose l hl using h2'
    let x : ℕ → ℝ := fun n => if n < 2 * N then (if n % 2 = 0 then U (n / 2) else W (n / 2)) else
      let k := (n - 2 * N) / 3
      let v := l (k / N) (k % N)
      if (n - 2 * N) % 3 = 0 then v.1 else if (n - 2 * N) % 3 = 1 then v.2.1 else 2 * v.2.2
    have xU {i : ℕ} (hi : i < N) : x (2 * i) = U i := by
      have h1 : 2 * i < 2 * N := by omega
      have h2 : 2 * i % 2 = 0 := by omega
      have h3 : 2 * i / 2 = i := by omega
      simp only [x, h1, h2, h3, ite_true]
    have xW {i : ℕ} (hi : i < N) : x (2 * i + 1) = W i := by
      have h1 : 2 * i + 1 < 2 * N := by omega
      have h2 : ¬ (2 * i + 1) % 2 = 0 := by omega
      have h3 : (2 * i + 1) / 2 = i := by omega
      simp only [x, h1, h2, h3, ite_true, ite_false]
    have xl {i j : ℕ} (hj : j < N) : x (2 * N + 3 * (i * N + j)) = (l i j).1 ∧
        x (2 * N + 3 * (i * N + j) + 1) = (l i j).2.1 ∧ x (2 * N + 3 * (i * N + j) + 2) = 2 * (l i j).2.2 := by
      have hN0 : 0 < N := by omega
      have d : (i * N + j) / N = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN0, Nat.div_eq_of_lt hj, Nat.zero_add]
      have m : (i * N + j) % N = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      generalize hk : i * N + j = k at d m
      have q0 : ¬ 2 * N + 3 * k < 2 * N := by omega
      have q1 : ¬ 2 * N + 3 * k + 1 < 2 * N := by omega
      have q2 : ¬ 2 * N + 3 * k + 2 < 2 * N := by omega
      have d0 : (2 * N + 3 * k - 2 * N) / 3 = k := by omega
      have d1 : (2 * N + 3 * k + 1 - 2 * N) / 3 = k := by omega
      have d2 : (2 * N + 3 * k + 2 - 2 * N) / 3 = k := by omega
      have m0 : (2 * N + 3 * k - 2 * N) % 3 = 0 := by omega
      have m1 : (2 * N + 3 * k + 1 - 2 * N) % 3 = 1 := by omega
      have m2 : (2 * N + 3 * k + 2 - 2 * N) % 3 = 2 := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [x, q0, d0, m0, d, m, ite_true, ite_false]
      · simp only [x, q1, d1, m1, d, m, ite_true, ite_false, one_ne_zero]
      · simp only [x, q2, d2, m2, d, m, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    refine ⟨x, fun p hp => ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨⟨t, i⟩, ht, hp⟩ := List.mem_flatMap.1 hp
      have ht := List.mem_zipIdx_iff_getElem?.1 ht
      refine itemPolys_iff.2 ?_ p hp
      rw [xU (lt ht), xW (lt ht)]; exact h1 i t ht
    · obtain ⟨⟨t, i⟩, ht, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨⟨t', j⟩, ht', hp⟩ := List.mem_flatMap.1 hp
      have ht := List.mem_zipIdx_iff_getElem?.1 ht
      have ht' := List.mem_zipIdx_iff_getElem?.1 ht'
      simp only at ht ht' hp
      split at hp
      · rename_i hij
        refine pairPolys_iff.2 ?_ p hp
        obtain ⟨e1, e2, e3⟩ := xl (i := i) (lt ht')
        rw [xU (lt ht), xW (lt ht), xU (lt ht'), xW (lt ht'), e1, e2, e3, mul_div_cancel_left₀ _ two_ne_zero]
        exact hl i j t t' hij ht ht'
      · exact absurd hp List.not_mem_nil

/-! ### The triangles of an instance -/

/-- The corners of a triangle in the plane. -/
def Triangle.corners (t : Triangle) : Plane × Plane × Plane := (toPlane t.apex, toPlane t.p, toPlane t.q)

theorem Triangle.rightIsosceles {t : Triangle} (h : t.Valid) : RightIsosceles t.corners := by
  obtain ⟨⟨a1, a2⟩, ⟨p1, p2⟩, ⟨q1, q2⟩⟩ := t
  obtain ⟨h0, h1, h2⟩ := h
  simp only [Prod.mk_sub_mk, ne_eq, Prod.mk_eq_zero, not_and_or] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp only [Triangle.corners, toPlane, Prod.mk_sub_mk]
    have : 0 < (p1 - a1) ^ 2 + (p2 - a2) ^ 2 := by
      rcases h0 with h | h
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (p2 - a2)]
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (p1 - a1)]
    exact_mod_cast this
  · simp only [Triangle.corners, toPlane, Prod.mk_sub_mk]; exact_mod_cast h1
  · simp only [Triangle.corners, toPlane, Prod.mk_sub_mk]; exact_mod_cast h2.symm

/-- The image of a triangle under an affine map. -/
theorem image_tri {α β γ α' β' γ' : ℝ} (t : Plane × Plane × Plane) :
    (fun z : Plane => ((α + β * z.1 + γ * z.2, α' + β' * z.1 + γ' * z.2) : Plane)) '' tri t =
      tri ((α + β * t.1.1 + γ * t.1.2, α' + β' * t.1.1 + γ' * t.1.2),
        (α + β * t.2.1.1 + γ * t.2.1.2, α' + β' * t.2.1.1 + γ' * t.2.1.2),
        (α + β * t.2.2.1 + γ * t.2.2.2, α' + β' * t.2.2.1 + γ' * t.2.2.2)) := by
  let l : Plane →ₗ[ℝ] Plane := IsLinearMap.mk'
    (fun z : Plane => ((β * z.1 + γ * z.2, β' * z.1 + γ' * z.2) : Plane)) ⟨fun x y => by
      ext <;> simp <;> ring, fun c x => by ext <;> simp <;> ring⟩
  let f : Plane →ᵃ[ℝ] Plane := ⟨fun z => (α + β * z.1 + γ * z.2, α' + β' * z.1 + γ' * z.2), l, fun p v => by
    ext <;> simp [l] <;> ring⟩
  have h := f.image_convexHull {t.1, t.2.1, t.2.2}
  rw [Set.image_insert_eq, Set.image_pair] at h
  exact h

theorem shifted_eq (t : Triangle × (ℕ × ℕ)) (v : Plane) :
    shifted t.1 v = tri ((shiftItem t).corners v.1 v.2) := by
  have h := image_tri (α := v.1) (β := 1) (γ := 0) (α' := v.2) (β' := 0) (γ' := 1) t.1.corners
  have e1 : shifted t.1 v = (fun z : Plane => ((v.1 + 1 * z.1 + 0 * z.2, v.2 + 0 * z.1 + 1 * z.2) : Plane)) ''
      tri t.1.corners := by
    refine Set.image_congr fun z _ => ?_
    ext <;> simp
  rw [e1, h]
  congr 1
  simp only [Triangle.corners, toPlane, Item.corners, shiftItem, Corner.val, shiftCorner, Form.val]
  push_cast
  ext <;> simp <;> ring

theorem rotated_eq (t : Triangle) (θ : ℝ) :
    rotated t θ = tri ((rotItem t).corners (Real.cos θ) (Real.sin θ)) := by
  set c := Real.cos θ with hc
  set s := Real.sin θ with hs
  have h := image_tri (α := t.center.1 - c * t.center.1 + s * t.center.2) (β := c) (γ := -s)
    (α' := t.center.2 - s * t.center.1 - c * t.center.2) (β' := s) (γ' := c) t.corners
  have e1 : rotated t θ = (fun z : Plane => ((t.center.1 - c * t.center.1 + s * t.center.2 + c * z.1 + -s * z.2,
      t.center.2 - s * t.center.1 - c * t.center.2 + s * z.1 + c * z.2) : Plane)) '' tri t.corners := by
    refine Set.image_congr fun z _ => ?_
    ext <;> simp only [rotate, ← hc, ← hs] <;> ring
  rw [e1, h]
  congr 1
  simp only [Triangle.corners, toPlane, Item.corners, rotItem, Corner.val, rotCorner, Form.val, Triangle.center]
  push_cast
  ext <;> simp <;> ring

theorem shiftItem_rightIsosceles {t : Triangle × (ℕ × ℕ)} (h : t.1.Valid) (u w : ℝ) :
    RightIsosceles ((shiftItem t).corners u w) := by
  obtain ⟨h0, h1, h2⟩ := t.1.rightIsosceles h
  simp only [Triangle.corners, toPlane, Prod.fst_sub, Prod.snd_sub] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Item.corners, shiftItem, Corner.val, shiftCorner, Form.val, Prod.fst_sub, Prod.snd_sub] <;>
    push_cast <;> [nlinarith; nlinarith; nlinarith]

theorem rotItem_rightIsosceles {t : Triangle} (h : t.Valid) {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1) :
    RightIsosceles ((rotItem t).corners u w) := by
  obtain ⟨h0, h1, h2⟩ := t.rightIsosceles h
  simp only [Triangle.corners, toPlane, Prod.fst_sub, Prod.snd_sub] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Item.corners, rotItem, Corner.val, rotCorner, Form.val, Prod.fst_sub, Prod.snd_sub] <;>
    push_cast
  · refine lt_of_lt_of_eq h0 ?_
    linear_combination (-(((t.p.1 : ℝ) - t.apex.1) ^ 2 + ((t.p.2 : ℝ) - t.apex.2) ^ 2)) * huw
  · linear_combination (u ^ 2 + w ^ 2) * h1
  · linear_combination (u ^ 2 + w ^ 2) * h2

end Doors.Real
