import Doors.Problems
import CslibFrontier.Computability.Complexity.Problems.Coloring

/-!
# The source problems of Chapters 5 and 6

The thesis cites the hardness of two problems from the literature:

* `NPHard encDrawnGraph DrawnPlanarThreeColoring` (Chapter 5) is proved in `Doors.Coloring.Reduction`.
* `ExistsRHard encDrawnETRInv DrawnPlanarETRInv` (Chapter 6) is proved in `Doors.ETR.Reduction`.

In both, the input comes with a plane drawing. The thesis computes such a drawing with an algorithm
from [NR04]; here the reductions compute the drawing themselves. We use
*visibility drawings*: vertices are horizontal bars and edges are vertical segments. Every planar
graph has one, of polynomial size and computable in polynomial time, and unlike drawings with point
vertices they put no bound on the degree.
-/

namespace Doors

open Cslib.Complexity Turing.MultiTapeTM

/-- A horizontal bar: its left end, its right end and its height. -/
structure Bar where
  /-- The left end. -/
  left : ℕ
  /-- The right end. -/
  right : ℕ
  /-- The height. -/
  height : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A graph together with one bar per vertex and one column per edge, in list order. -/
structure DrawnGraph where
  /-- The graph. -/
  graph : Graph
  /-- One bar per vertex. -/
  bars : List Bar
  /-- The `x`-coordinate of each edge. -/
  columns : List ℕ
  deriving DecidableEq, Repr, Inhabited

namespace DrawnGraph

/-- The bar of a vertex. -/
def bar (g : DrawnGraph) (v : ℕ) : Bar := g.bars.getD (g.graph.vertices.idxOf v) default

/-- The drawing is a visibility drawing of the loopless graph. -/
structure IsVisibilityDrawing (g : DrawnGraph) : Prop where
  /-- Vertices are listed once. -/
  vertices_nodup : g.graph.vertices.Nodup
  /-- One bar per vertex. -/
  bars_length : g.bars.length = g.graph.vertices.length
  /-- One column per edge. -/
  columns_length : g.columns.length = g.graph.edges.length
  /-- Edges join two different listed vertices. -/
  edges_valid : ∀ e ∈ g.graph.edges, e.1 ∈ g.graph.vertices ∧ e.2 ∈ g.graph.vertices ∧ e.1 ≠ e.2
  /-- Bars are not reversed. -/
  bars_valid : ∀ b ∈ g.bars, b.left ≤ b.right
  /-- Bars at the same height are disjoint. -/
  bars_disjoint : g.bars.Pairwise fun b c => b.height = c.height →
    b.right < c.left ∨ c.right < b.left
  /-- Different edges use different columns. -/
  columns_nodup : g.columns.Nodup
  /-- Every edge joins its two bars and crosses no third bar. -/
  edges_visible : ∀ i (h : i < g.graph.edges.length),
    let e := g.graph.edges[i]
    let x := g.columns.getD i 0
    let b := g.bar e.1
    let c := g.bar e.2
    (b.left ≤ x ∧ x ≤ b.right) ∧ (c.left ≤ x ∧ x ≤ c.right) ∧ b.height ≠ c.height ∧
      ∀ v ∈ g.graph.vertices, v ≠ e.1 → v ≠ e.2 → (g.bar v).left ≤ x → x ≤ (g.bar v).right →
        (g.bar v).height < min b.height c.height ∨ max b.height c.height < (g.bar v).height

end DrawnGraph

/-- Encoding of bars. -/
enc_structure encBar : Bar where
  left : encNat, right : encNat, height : encNat

/-- Encoding of drawn graphs. -/
enc_structure encDrawnGraph : DrawnGraph where
  graph : encGraph, bars : (encList encBar), columns : (encList encNat)

/-- Planar 3-Coloring with a supplied drawing. NP-hardness: [GJ79], with [NR04] for the drawing. -/
def DrawnPlanarThreeColoring : Set DrawnGraph :=
  {g | g.IsVisibilityDrawing ∧ g.graph ∈ ThreeColoring}

/-- An instance of ETR-INV*: the variables are `0, …, numVars - 1`, and each list holds the
constraints of one kind. -/
structure ETRInv where
  /-- The number of variables. -/
  numVars : ℕ
  /-- The constraints `x = 1`. -/
  one : List ℕ
  /-- The constraints `x + y ≤ z`, as `((x, y), z)`. -/
  addLe : List ((ℕ × ℕ) × ℕ)
  /-- The constraints `x + y ≥ z`, as `((x, y), z)`. -/
  addGe : List ((ℕ × ℕ) × ℕ)
  /-- The constraints `x * y ≤ 1`. -/
  mulLe : List (ℕ × ℕ)
  /-- The constraints `x * y ≥ 1`. -/
  mulGe : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

namespace ETRInv

/-- The variables of each constraint, without repetition. -/
def constraintVars (I : ETRInv) : List (List ℕ) :=
  (I.one.map fun x => [x]) ++ ((I.addLe ++ I.addGe).map fun c => [c.1.1, c.1.2, c.2].dedup) ++
    ((I.mulLe ++ I.mulGe).map fun c => [c.1, c.2].dedup)

/-- The variable-constraint incidence graph: vertices below `numVars` are variables, and the
following ones are constraints. -/
def incidenceGraph (I : ETRInv) : Graph where
  vertices := List.range (I.numVars + I.constraintVars.length)
  edges := I.constraintVars.zipIdx.flatMap fun c => c.1.map fun x => (x, I.numVars + c.2)

/-- Every constraint uses declared variables only. -/
def Valid (I : ETRInv) : Prop := ∀ c ∈ I.constraintVars, ∀ x ∈ c, x < I.numVars

/-- The assignment `v` lies in the range `[1/2, 4]` and satisfies all constraints. -/
def Solution (I : ETRInv) (v : ℕ → ℝ) : Prop :=
  (∀ x < I.numVars, 1 / 2 ≤ v x ∧ v x ≤ 4) ∧ (∀ x ∈ I.one, v x = 1) ∧
    (∀ c ∈ I.addLe, v c.1.1 + v c.1.2 ≤ v c.2) ∧ (∀ c ∈ I.addGe, v c.2 ≤ v c.1.1 + v c.1.2) ∧
    (∀ c ∈ I.mulLe, v c.1 * v c.2 ≤ 1) ∧ (∀ c ∈ I.mulGe, 1 ≤ v c.1 * v c.2)

end ETRInv

/-- An ETR-INV* instance with a drawing of its incidence graph. -/
structure DrawnETRInv where
  /-- The constraint system. -/
  system : ETRInv
  /-- One bar per variable and constraint. -/
  bars : List Bar
  /-- One column per incidence. -/
  columns : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of ETR-INV* instances. -/
enc_structure encETRInv : ETRInv where
  numVars : encNat, one : (encList encNat), addLe : (encList (encProd encPoint encNat)),
  addGe : (encList (encProd encPoint encNat)), mulLe : (encList encPoint),
  mulGe : (encList encPoint)

/-- Encoding of drawn ETR-INV* instances. -/
enc_structure encDrawnETRInv : DrawnETRInv where
  system : encETRInv, bars : (encList encBar), columns : (encList encNat)

/-- **Definition 6.5**, Planar-ETR-INV*, with a supplied drawing. `∃ℝ`-hardness: [LMM18, Theorem 3],
with [NR04] for the drawing. -/
def DrawnPlanarETRInv : Set DrawnETRInv :=
  {I | I.system.Valid ∧
    (⟨I.system.incidenceGraph, I.bars, I.columns⟩ : DrawnGraph).IsVisibilityDrawing ∧
    ∃ v, I.system.Solution v}

end Doors
