import Doors.Hypotheses

/-!
# Tests of the definitions

Small YES- and NO-instances of the decision problems. They guard against definitions that are
accidentally empty, trivial, or different from what the thesis means.
-/

namespace Doors.Tests

open Cslib.Complexity

/-! ### Placement -/

/-- The middle of a threshold belongs to every door on it. -/
theorem middle_mem (S : Shape) (d : Threshold) (o : Orientation) :
    (2⁻¹ : ℝ) • (toPlane d.a + toPlane d.b) ∈ doorRegion S d o := by
  refine ⟨(2⁻¹, 0), by cases S <;> norm_num [Shape.base], ?_⟩
  obtain ⟨s, h⟩ := o
  cases h <;> ext <;> simp [Threshold.hingePoint, Threshold.along] <;> ring

/-- One door can always be placed. -/
example : [⟨(0, 0), (4, 0)⟩] ∈ DoorPlacement :=
  ⟨by decide, fun _ => default, fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩

/-- A degenerate threshold is not a valid input. -/
example : [⟨(0, 0), (0, 0)⟩] ∉ DoorPlacement := fun h => absurd h.1 (by decide)

/-- Two crossing thresholds cannot both carry a door. -/
example : [⟨(0, 1), (2, 1)⟩, ⟨(1, 0), (1, 2)⟩] ∉ DoorPlacement := by
  rintro ⟨-, p, hp⟩
  have h0 := middle_mem .circular ⟨(0, 1), (2, 1)⟩ (p ⟨0, by decide⟩)
  have h1 := middle_mem .circular ⟨(1, 0), (1, 2)⟩ (p ⟨1, by decide⟩)
  have e : (2⁻¹ : ℝ) • (toPlane (0, 1) + toPlane (2, 1)) =
      (2⁻¹ : ℝ) • (toPlane (1, 0) + toPlane (1, 2)) := by
    ext <;> norm_num [toPlane]
  exact hp ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp) ⟨_, h0, e ▸ h1⟩

/-- The same holds for squared doors. -/
example : [⟨(0, 1), (2, 1)⟩, ⟨(1, 0), (1, 2)⟩] ∉ SquaredDoorPlacement := by
  rintro ⟨-, s, hs⟩
  have h0 := middle_mem .squared ⟨(0, 1), (2, 1)⟩ ⟨s ⟨0, by decide⟩, false⟩
  have h1 := middle_mem .squared ⟨(1, 0), (1, 2)⟩ ⟨s ⟨1, by decide⟩, false⟩
  have e : (2⁻¹ : ℝ) • (toPlane (0, 1) + toPlane (2, 1)) =
      (2⁻¹ : ℝ) • (toPlane (1, 0) + toPlane (1, 2)) := by
    ext <;> norm_num [toPlane]
  exact hs ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp) ⟨_, h0, e ▸ h1⟩

/-! ### 2-SAT -/

/-- The formula `x = y`. -/
def equal : Cslib.Logic.PL.CNF ℕ := [[(0, true), (1, false)], [(0, false), (1, true)]]

/-- From `x = y = 0` neither variable can be flipped, although `x = y = 1` is satisfying too. -/
example : (⟨equal, [], 0⟩ : VariableFlipInstance) ∉ VariableFlipTwoSat := by
  rintro ⟨-, -, -, t, ht, hne⟩
  rcases ht.cases_head with rfl | ⟨u, ⟨hu, x, hx, rfl⟩, -⟩
  · exact hne rfl
  · simp only [equal, Cslib.Logic.PL.CNF.vars, List.flatten_cons, List.flatten_nil, List.map_append,
      List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hx' : x = 0 ∨ x = 1 := by tauto
    rcases hx' with rfl | rfl <;> simp [equal, trueOn] at hu

/-- In the formula `x ∨ y`, the variable `x` can be flipped from `x = y = 1`. -/
example : (⟨[[(0, true), (1, true)]], [0, 1], 0⟩ : VariableFlipInstance) ∈ VariableFlipTwoSat :=
  ⟨by simp, by simp [trueOn], by simp [Cslib.Logic.PL.CNF.vars], _,
    .single ⟨by simp [trueOn], 0, by simp [Cslib.Logic.PL.CNF.vars], rfl⟩, by simp⟩

/-! ### Motion planning -/

namespace Motion

open Doors.Motion

/-- Two cells `(1, 1)` and `(2, 1)` surrounded by walls, with a door between them. -/
def twoCells (side : Bool) : Floor where
  doors := [⟨⟨true, 2, 1⟩, side, false⟩]
  walls := [⟨false, 1, 1⟩, ⟨false, 2, 1⟩, ⟨false, 1, 2⟩, ⟨false, 2, 2⟩, ⟨true, 1, 1⟩, ⟨true, 3, 1⟩]
  start := (1, 1)
  target := (2, 1)

theorem twoCells_valid (side : Bool) : (twoCells side).Valid := by
  refine ⟨⟨1, 1, 3, 2, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩, by simp [twoCells]⟩
  · intro x h1 h2; interval_cases x <;> simp [twoCells]
  · intro y h1 h2; interval_cases y; simp [twoCells]
  · simp [twoCells, Border.InBox]
  · simp [twoCells, Border.InBox]
  · simp [twoCells]

/-- The only door of `twoCells`. -/
theorem eq_zero {side : Bool} (i : Fin (twoCells side).doors.length) : i = ⟨0, by simp [twoCells]⟩ :=
  Subsingleton.elim (α := Fin 1) _ _

/-- Once the door is open, the threshold is free. -/
theorem free_of_open {side : Bool} {z : Fin (twoCells side).doors.length → Bool}
    (hz : z ⟨0, by simp [twoCells]⟩ = true) : (twoCells side).Free z ⟨true, 2, 1⟩ := by
  refine ⟨by simp [twoCells], fun j h => ?_⟩
  rw [eq_zero j, Floor.DoorOccupies, ite_eq_left hz] at h
  obtain ⟨c, h⟩ := h
  cases h

/-- A door that opens away from the agent can be pushed, and then the agent walks through. -/
example : twoCells true ∈ PushOpenDoors := by
  refine ⟨twoCells_valid _, Function.update (fun _ => false) ⟨0, by decide⟩ true, ?_⟩
  refine .head (.push (i := ⟨0, by decide⟩) (c' := (2, 1)) (b := ⟨false, 2, 1⟩) rfl rfl
    (.inl (.vertical 1 1)) (.right 2 1 false) fun j => ?_) (.single (.walk (b := ⟨true, 2, 1⟩)
      (.inl (.vertical 1 1)) (free_of_open (by simp))))
  rw [eq_zero j]
  simp [Floor.DoorOccupies, twoCells]

/-- A door that opens towards the agent can be pulled. -/
example : twoCells false ∈ PullOpenDoors := by
  refine ⟨twoCells_valid _, Function.update (fun _ => false) ⟨0, by decide⟩ true, ?_⟩
  refine .head (.pull (i := ⟨0, by decide⟩) (c' := (2, 1)) (b := ⟨false, 1, 1⟩) rfl rfl
    (.inl (.vertical 1 1)) (.left 1 1 false) fun j => ?_) (.single (.walk (b := ⟨true, 2, 1⟩)
      (.inl (.vertical 1 1)) (free_of_open (by simp))))
  rw [eq_zero j]
  simp [Floor.DoorOccupies, twoCells]

/-- A door that opens towards the agent cannot be pushed, so the agent is stuck. -/
example : twoCells false ∉ PushOpenDoors := by
  rintro ⟨-, z, h⟩
  have key : ∀ s, Relation.ReflTransGen ((twoCells false).Step {.push})
      ((1, 1), fun _ => false) s → s = ((1, 1), fun _ => false) := by
    intro s hs
    induction hs with
    | refl => rfl
    | tail _ h ih =>
      subst ih
      cases h with
      | walk hb hf =>
        exfalso
        rcases hb with hb | hb <;> cases hb <;> first
          | (refine hf.1 ?_; simp [twoCells]; done)
          | (refine hf.2 ⟨0, by decide⟩ ?_; simp [Floor.DoorOccupies, twoCells])
      | @push _ c' _ i b _ _ hb ho _ =>
        exfalso
        obtain rfl := eq_zero i
        change OpensInto ⟨⟨true, 2, 1⟩, false, false⟩ c' b at ho
        change Between ⟨true, 2, 1⟩ (1, 1) c' at hb
        cases ho
        rcases hb with hb | hb <;> cases hb
      | pull h => simp at h
  have := congrArg (fun s => s.1) (key _ h)
  simp [twoCells] at this

/-- The orientation in the plane agrees with the one on the grid. -/
example (x y : ℕ) (h : Bool) :
    (Door.toThreshold ⟨⟨true, x, y⟩, true, h⟩).openingDir (Door.toOrientation ⟨⟨true, x, y⟩, true, h⟩)
      = .right ∧
    (Door.toThreshold ⟨⟨false, x, y⟩, true, h⟩).openingDir
      (Door.toOrientation ⟨⟨false, x, y⟩, true, h⟩) = .up := by
  simp [Door.toThreshold, Door.toOrientation, Threshold.openingDir]

end Motion

/-! ### Real triangles -/

/-- A triangle that cannot move. -/
def fixedTriangle : Real.Triangle × (ℕ × ℕ) := (⟨(0, 0), (1, 0), (0, 1)⟩, (0, 0))

/-- Two copies of the same immovable triangle overlap. The formula of Lemma 6.4 accepts them. -/
example : (⟨[fixedTriangle, fixedTriangle], []⟩ : Real.Instance) ∉
    Real.RealTriangularDoorPlacement := by
  rintro ⟨-, v, θ, hv, h⟩
  have h01 := h (i := .inl ⟨0, by decide⟩) (j := .inl ⟨1, by decide⟩) (by simp)
  have e : v ⟨0, by decide⟩ = v ⟨1, by decide⟩ := by
    have h0 := hv ⟨0, by decide⟩
    have h1 := hv ⟨1, by decide⟩
    simp only [fixedTriangle, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.cast_zero] at h0 h1
    ext <;> linarith [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]
  simp only [Real.Instance.arrangement, List.get_eq_getElem, List.getElem_cons_zero,
    List.getElem_cons_succ, e, disjoint_self, Set.bot_eq_empty] at h01
  have hne : (interior (Real.shifted fixedTriangle.1 (v ⟨1, by decide⟩))).Nonempty := by
    have := (Homeomorph.addLeft (v ⟨1, by decide⟩)).image_interior fixedTriangle.1.region
    rw [Real.shifted, show (fun x => v ⟨1, by decide⟩ + x) = Homeomorph.addLeft (v ⟨1, by decide⟩)
      from rfl, ← this]
    refine Set.Nonempty.image _ ⟨(1 / 4, 1 / 4), mem_interior.2
      ⟨{q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}, ?_, ?_, by norm_num⟩⟩
    · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
      refine mem_convexHull_of_exists_fintype ![1 - x - y, x, y]
        ![Real.toPlane (0, 0), Real.toPlane (1, 0), Real.toPlane (0, 1)] ?_ ?_ ?_ ?_
      · intro i; fin_cases i <;> simp at * <;> linarith
      · simp only [Fin.sum_univ_three]; simp; ring
      · intro i; fin_cases i <;> simp [fixedTriangle]
      · ext <;> simp [Fin.sum_univ_three, Real.toPlane]
    · refine (isOpen_lt (f := fun _ => 0) (g := Prod.fst) (by fun_prop) (by fun_prop)).inter
        ((isOpen_lt (f := fun _ => 0) (g := Prod.snd) (by fun_prop) (by fun_prop)).inter
          (isOpen_lt (f := fun q : Plane => q.1 + q.2) (g := fun _ => 1) (by fun_prop)
            (by fun_prop)))
  exact hne.ne_empty h01

/-! ### Drawn graphs and constraint systems -/

/-- The triangle graph with a visibility drawing. -/
def drawnTriangle : DrawnGraph where
  graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩
  bars := [⟨0, 2, 0⟩, ⟨0, 1, 1⟩, ⟨1, 2, 2⟩]
  columns := [0, 1, 2]

theorem drawnTriangle_isVisibilityDrawing : drawnTriangle.IsVisibilityDrawing where
  vertices_nodup := by decide
  bars_length := rfl
  columns_length := rfl
  edges_valid := by decide
  bars_valid := by decide
  bars_disjoint := by decide
  columns_nodup := by decide
  edges_visible := by decide

example : drawnTriangle ∈ DrawnPlanarThreeColoring := by
  refine ⟨drawnTriangle_isVisibilityDrawing, ⟨⟨fun v => ⟨v.1 % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply] at h
  simp only [drawnTriangle, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at h ⊢

/-- The system `x = 1` is solvable. -/
example : (⟨⟨1, [0], [], [], [], []⟩, [⟨0, 0, 0⟩, ⟨0, 0, 1⟩], [0]⟩ : DrawnETRInv) ∈
    DrawnPlanarETRInv := by
  refine ⟨by simp [ETRInv.Valid, ETRInv.constraintVars], ?_, fun _ => 1, ?_⟩
  · constructor <;> decide
  · refine ⟨fun _ _ => by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- The system `x + x ≤ x` is not solvable, because `x ≥ 1/2`. -/
example (b : List Bar) (c : List ℕ) :
    (⟨⟨1, [], [((0, 0), 0)], [], [], []⟩, b, c⟩ : DrawnETRInv) ∉ DrawnPlanarETRInv := by
  rintro ⟨-, -, v, hv, -, h, -⟩
  have h0 := (hv 0 (by simp)).1
  have h1 := h ((0, 0), 0) (by simp)
  simp only at h1
  linarith

end Doors.Tests
