# Plan: formalizing "On the Computational Complexity of Doors" in Lean 4

Status (2026-12-22): M0, M1 and M2 are done. The statements are in
`lean/Doors/Statements.lean`; 9 of 23 are proved, the other 14 still say `sorry`. Next is M3.

Decisions by the author (2026-12-21):
1. Use the repaired AND gadget from 3.1.
2. Chapter 3 reduces from the library's drawn planar 3-SAT variant.
3. The named hypotheses for Chapters 5 and 6 are acceptable for now.

Decisions by the author (2026-12-22):

4. Use the repaired gadget for z >= x + y from 3.1b.
5. The hypotheses for Chapters 5 and 6 may be about inputs that come with a planar drawing.
6. Start the proofs of M2.

## 1. Goal

Prove these in Lean, with no `sorry` and no custom axioms, about real Turing-machine classes:

| Thesis | Lean target | Conditional on |
|---|---|---|
| Thm 3.5, Rem 3.6 | `DoorPlacement_npComplete` (also for axis-parallel thresholds of length 2) | nothing |
| Thm 3.8, Rem 3.9 | `SquaredDoorPlacement_mem_P`, and the general two-option version | nothing |
| Lem 4.3-4.4, Thm 4.5, 4.8 | 2-SAT majority, reconfiguration and variable-flip in P | nothing |
| Cor 4.6, 4.9, Rem 4.10 | squared reconfiguration / replacement in P | nothing |
| Thm 4.15, Cor 4.16, Rem 4.17 | `DoorReplacement_pspaceComplete`, `DoorReconfiguration_pspaceComplete` | nothing (needs the gadget repair in 3.1) |
| Lem 5.2, Thm 5.9, Rem 5.10, Thm 5.11 | Push-Open and Push/Pull-Open NP-complete | nothing (reduction from SAT, see M6) |
| Lem 6.4, Thm 6.7 | `RealTriangularDoorPlacement` complete for ∃ℝ | nothing (Planar-ETR-INV* proved ∃ℝ-hard, see M10) |

## 2. Foundation

Base library: `cslib-community/complexitylib` (Lean v4.37.0, Mathlib v4.37.0, Apache-2.0).
The needed part is built in `lean/`. `#print axioms` on the library theorems named below shows only
`propext`, `Classical.choice` and `Quot.sound` (checked 2026-12-22).

| Needed | Available |
|---|---|
| P, NP, PSPACE, NPSPACE, reductions, hardness, completeness | yes, over multi-tape Turing machines |
| Savitch (Lem 4.12) | `NPSPACE_eq_PSPACE` |
| 2-SAT in P | `TwoSAT.mem_NL` with `NL_subset_P` |
| Poly-time proofs for concrete functions | `polytime` tactic |
| NCL (Thm 4.14) | `PlanarAndOrNCLEdge_pspaceComplete`, `PlanarAndOrNCL_pspaceComplete` |
| Planar 3-SAT | `DrawnPlanarThreeSATThree_npHard`: input includes an integer orthogonal drawing |
| ETR | the language `ETR`, the class `ExistsReal` (same definition as our `ExistsR`), NP ⊆ ∃ℝ ⊆ PSPACE |
| Planar Monotone 3-SAT, Planar 3-Coloring, Push-1, ETR-INV, Planar-ETR-INV* | no |

Only about 820 of its roughly 20,000 modules are in the import closure we need.

## 3. Problems found in the thesis

### 3.1 Needs a repair: the AND gadget (Fig. 4.5 and 4.6, Thm 4.15)

Coordinates taken from the PDF vector data, in grid units:
A = [0,4] at y=0, B = [6,10] at y=0, C = [3,7] at y=5.

The thesis says C must face outward unless A and B both do, and that "the fixed sides of the doors
do not matter". They do matter. Take A opening up with its hinge at (0,0) and C opening down with
its hinge at (7,5). The hinges are sqrt(74) = 8.6 apart and the radii add up to 8, so the doors are
disjoint. The gadget therefore allows {A, C} and {B, C} inward. That is the OR gadget's behaviour,
and the reduction can answer YES on NO instances.

Repair, still with axis-parallel thresholds of length 4, so Remark 4.17 survives:
**A = [0,4] at y=0, B = [5,9] at y=2, C = [2,6] at y=5.**
An exact rational check and an independent sampling check both give exactly the inward sets
{}, {A}, {B}, {A,B}, {C}, also with edge doors attached 5 units out, and every allowed single-door
side change is reachable. The theorem should stand; only the gadget changes.

Both facts are proved in `lean/Doors/Gadgets/And.lean`: `thesis_and_fails` for the thesis gadget,
`and_forces` and `and_allows` for the repaired one.

### 3.1b Needs a repair: the gadget for z >= x + y (Fig. 6.5, Thm 6.7)

Found in M1; the author approved the repair below on 2026-12-22. Coordinates from the PDF, in drawing units
(one unit is 1/2 in value), as drawn with x = y = 1.5 and z = 3: the addition triangle has corners
(36,38), (4,38), (36,6). The pusher of y has corners (-1,46), (-9,38), (7,38), and the pusher of x
has corners (44,1), (36,9), (36,-7).

The two pushers touch the addition triangle only near its sharp corners, along 3 units. For larger
values they slip past these corners. With x = y = z = 4, shift the addition triangle by (-4, +2).
Its hypotenuse and the slanted sides of both pushers then lie on the line X + Y = 40, so no two
triangles overlap, although 4 + 4 > 4. On the grid of values with step 1/2, 364 of 512 triples
(x, y, z) are wrongly accepted, and none is wrongly rejected.

Repair: slide the whole y gadget 8 units to the right and the whole x gadget 8 units up,
along the sides of the addition triangle, so that the contact is 11 units long. All 512 triples are
then correct. Slides of 7 and 9 also work; 6 and 10 do not. This is a grid test, not a proof.

### 3.2 Needs a corrected argument

- **Lem 6.4, `InteriorDisjoint`.** Two identical triangles have no crossing edges and no corner in the
  other's interior, so the predicate calls them disjoint. Use a separating line instead.
- **Lem 6.4, the formula.** `Shifted` and `Rotated` sit inside conjunctions over i ≠ j, so they vanish
  when n = 1 or m = 1. They need their own conjunctions. `Rotated(t'_{r,i}, t_{r,j})` should use
  `t_{r,i}`.
- **Thm 4.8, "t is satisfying".** Missing case: if ¬l is in G', then l' is in G' by the implication edge.
- **Lem 5.2.** The verifier must also check that the border the door swings onto is free of doors.
- **Rem 3.9 and 4.10.** Need the assumption that interference is decidable in polynomial time.

### 3.3 Slips

- Thm 3.8: for true/true interference the clause should be (¬x_i ∨ ¬x_j).
- Thm 3.5, converse: true and false are swapped relative to Fig. 3.4.
- NCL legality: inflow must be *at least* c_v, not "sum up to" it.
- Thm 5.9: the NAND-1 text describes N-S and W-E, but Fig. 5.10 and Lem 5.7 have N-W and S-E.
  The XOR text says "continue to D" and means E.
- Def 2.3 (TQBF): a closed formula is true or false; there is no assignment to ask for.

- Section 5.2, Fig. 5.16: after a B-C traversal, A-B is still open, although the text says that future
  A-B traversals are impossible. Harmless for the composed gadgets.

### 3.4 What was checked

All gadgets were tested by computer with coordinates from the PDF vector data. Only two fail: AND
(3.1) and z >= x + y (3.1b).

- **Ch. 3 and 4**, exact arithmetic: transport, split, both clause gadgets, OR, self-loop (Fig. 4.10).
  The clause gadget works only because touching counts as interference (Ch. 2), so the Lean definition
  uses closed regions in Ch. 3-5 and open interiors in Ch. 6.
- **Ch. 5**, exhaustive simulation: one-way, fork, XOR, NAND-1, NAND-2 match Lemmas 5.5-5.8, also when
  built from the push/pull gadgets of Fig. 5.15 and 5.16. No two doors within a gadget touch, which
  supports Remark 5.10.
- **Ch. 6**, on a grid of values: variable, copy and split, x + y >= z (512 triples), x*y >= 1 and
  x*y <= 1 (225 pairs each, with sampled and tangent rotation angles).

These tests cover single gadgets. How gadgets are joined in the reductions is checked by the proofs.

### 3.5 Claims of the thesis that this plan does not cover

The tables in the introduction also list the Open/Close variants of the motion problems as members of
PSPACE, and the squared and circular real placement problems as members of ∃ℝ. The thesis does not
define these problems formally, so they are not among the Lean statements.

## 4. Modelling decisions

- **Threshold**: two distinct points of ℕ × ℕ. **Orientation**: `Bool × Bool` (side, hinge), with a
  lemma linking it to the thesis's O × O, which also contains meaningless pairs.
- **Door regions**: closed subsets of the real plane. Interference is non-empty intersection.
- **Gadget proofs by certificate**: a rational common point shows interference, a separating line
  shows disjointness. Both are cheap `norm_num`/`decide` checks.
- **Moves**: `Relation.ReflTransGen` of single-door changes that keep the placement legal.
- **One tile framework for Ch. 3, 4 and 6**: scale the drawing by a constant and replace each vertex,
  bend and edge unit by a tile. Tiles interact only at ports, so local checks give global correctness.
- **Ch. 3 reduces from `DrawnPlanarThreeSATThree`** instead of Planar Monotone 3-SAT. The transport
  and clause gadgets are the thesis's own, the split gadget inside the tiles is new (Figure 3.6 does not
  fit all positions; the thesis's version is proved separately). The result is unconditional.
- **Ch. 6 uses new tiles** (belts, one floating triangle for sums, one turning triangle for products,
  after the idea of Figures 6.7 and 6.8), so the repair of Figure 6.5 is not used in the Lean proof.

- **Supplied drawings** in the hypotheses for Ch. 5 and 6: the input contains a visibility drawing
  (vertices are horizontal bars, edges are vertical segments). The hypotheses therefore combine the
  cited hardness result with the drawing algorithm of [NR04]. See `lean/Doors/Hypotheses.lean`.

## 5. Milestones

Lines are rough guesses. Times are Claude's own working time including Lean feedback, low confidence.

| | Content | Depends on | Lines | Time |
|---|---|---|---|---|
| M0 (done) | Lake project; build the needed library slice; `#print axioms` on every imported theorem | - | 100 | build time unknown |
| M1 (done) | Definitions, all theorem statements, exact check of the remaining gadgets | M0 | 1,000 | 30 min |
| M2 (done) | Ch. 3.2 and 4.1: 2-SAT, majority, reconfiguration, variable flip, squared doors | M1 | 1,500 | 45 min |
| M3 (done) | Ch. 3.1: tile framework, DoorPlacement NP-complete | M1 | 5,000 | 2 h |
| M4 (done) | Ch. 4.2: repaired AND, asynchronous NCL simulation, PSPACE-completeness | M3 | 5,000 | 2 h |
| M5 (done) | Ch. 6: ∃ℝ, membership, windmill / addition / inversion gadgets, reduction | M3 | 6,000 | 2.5 h |
| M6 (done) | Ch. 5: membership, and hardness by a new reduction from SAT on a grid of 7×7 tiles. It replaces the [DDHO03] reduction, so the gadget lemmas 5.5-5.8 of the thesis are not formalized | M1 | 7,000 | 3 h |
| M7 (done) | Prove that Planar 3-Coloring is NP-hard, see section 9 A | M6 | 700 | - |
| M7b (done) | One Challenge file per chapter, `lean/Challenge/Chapter3.lean` to `Chapter6.lean`, accepted by `lake comparator --config Challenge/chapterN.json` (run in `lean/`); requested by the author on 2026-12-22 | M3-M7 | 200 | - |
| M8 (done) | Axiom audit, index (`lean/README.md`), corrections (`THESIS_CORRECTIONS.md`) | all | 200 | - |
| M9 (partly done) | Open questions of the thesis, see section 8 and `OPEN_QUESTIONS.md` | M8 | 1,300 | open |
| M10 (done) | Planar-ETR-INV* is ∃ℝ-hard (`lean/Doors/ETR/Reduction.lean`), so Theorem 6.7 has no hypothesis left; audit of M8 repeated | M5 | 6,000 | - |
| M11 | Pull- and Push/Pull-Open/Close-Doors are PSPACE-hard, in Lean, see section 8 | M9 | 7,000+ | open |

Order changed on 2026-12-22 (the author asked for both, without an order): M10 first, because it removes the last
hypothesis of a thesis theorem and follows published proofs; M11 needs gadgets that the searches have not found.

M2 is the first complete result. M3, M5 and M6 can be reordered; M4 needs M3.

### Key lemmas

- **M2** (proved, in `lean/Doors/TwoSat` and `lean/Doors/Squared`): `eval_maj` (4.3);
  `Flips.differences` (4.4); `agree_greedy_iff` (4.5); `flip_iff` (4.8); `placement_iff` (3.9);
  `squareConflict_iff` (3.8). Theorem 4.8 is reduced to Theorem 4.5 instead of using the implication
  graph: the goal is the old assignment, changed by all values that the flip forces.
- **M3**: `transport_forces`, `split_forces`, `clause_legal_iff`; `chain_forces` by induction;
  `placement_iff_satisfiable`; `computableInPolyTime_toDoors`.
- **M4**: `and_legal_iff`, `or_legal_iff`; fibre connectivity (hinges can always be rearranged without
  changing sides); the projection from door states to NCL states, where an edge in transit counts as
  pointing away from both ends.
- **M5**: `windmill_all_equal` (a cycle of four inequalities); `add_ge`, `add_le`; `inv_ge`, `inv_le`
  by similar triangles; rotation encoded as c² + s² = 1.
- **M6**: gadget traversal tables by finite check, starting from the one-way and block gadgets
  (Fig. 5.13); state monotonicity (doors never close); the Eulerian-tour argument.

## 6. Risks

1. **M6 is the hardest part.** Solved by a different reduction, from SAT. The original risk: The thesis cites [DDHO03] and does not reprove it, but the door version
   needs that whole reduction, including a planar Eulerian tour. Fallback: prove membership and all
   gadget theorems, and take the reduction as a hypothesis.
2. **NCL drawings.** The library's planarity is only the existence of an embedding. A reduction needs
   a computed drawing, so M4 should build on the library's layered planar diagrams instead.
3. **NP membership with slanted doors.** Exact quarter-disc intersection involves square roots and
   needs a poly-time sign test. Fallback: axis-parallel thresholds first (this covers Remark 3.6).
   **Solved: Theorem 3.5 holds for thresholds at any angle.**
4. **Chapter 6 gadgets.** M1 found one that fails (3.1b). Solved: the Lean proof uses its own gadgets.
5. **Young library.** Pin one commit and wrap its API in a single file.

## 7. Rules for the finished development

- Statements are reviewed by the author before proof work starts (end of M1).
- Each theorem's docstring names the thesis item and any deviation from it.
- CI-style check: no `sorry`, no `native_decide`, axioms limited to `propext`, `Classical.choice`,
  `Quot.sound`.

## 8. Open questions of the thesis (M9, requested by the author on 2026-12-22)

Results, methods and gaps are in `OPEN_QUESTIONS.md`; the Lean statements are in `lean/Doors/Open/Statements.lean`.

- Proved in Lean: Pull-Open-Doors is NP-complete, and in P for legal placements of squared or circular doors.
- Proved in Lean, for the closing rule in `lean/Doors/Open/Problems.lean`: Push-Open/Close-Doors is NP-complete;
  Pull-Open/Close-Doors is in P for legal placements. The author confirmed this rule on 2026-12-22.
- On paper: Pull- and Push/Pull-Open/Close-Doors are PSPACE-complete if the input says which doors start open.
- Proved in Lean (M11, part a): all three Open/Close variants are in PSPACE, with all doors closed at the start and with
  the open doors given in the input (`lean/Doors/Open/PSpace.lean`; comparator `chapterOpen` passed).
- Open: the same when all doors start closed; real placement with squared and circular doors (gadget tests only).

### M11 plan (the author asked for it, and for M10, on 2026-12-22)

1. Search small floors for gadgets: a locking 2-toggle whose all-closed state is a crossed state, a crossing
   locking 2-toggle, and an A/BA crossover. With these, floors in which all doors start closed suffice.
2. Reduce from the library's plane-word NCL (`PlaneWordAndOrNCLEdge`), reusing the tile layout of Chapter 4, with the
   planar construction of Demaine, Hendrickson and Lynch (arXiv 1812.03592, Theorem 10).
3. Check the tile behaviour by kernel computation, prove soundness, completeness and polynomial time.

### M11 part b: findings of the design phase (2026-12-22)

- **No crossing of door wires.** A chain of doors that carries the direction of a constraint-logic edge from one end
  to the other occupies all of its borders whenever either end uses the edge (each link of the implication chain is
  a border occupied in the implied state). So the agent can cross such a wire only while the edge points to neither
  end. Every reduction therefore needs gadgets in which the agent crosses an edge dynamically: weak crossovers.
- **Pull-only floors are reversible.** Every step can be undone at once (pull open and pull shut from the same cell),
  so the floor's state graph is undirected. Universality results for irreversible gadgets (self-closing doors,
  Ani et al., arXiv 2006.01256) do not apply to pulling; the reversible route of Demaine, Hendrickson and Lynch
  (ITCS 2020, Theorem 10) is the one that fits both pull and push/pull.
- **That route, in detail:** planar NCL; each edge has two locking 2-toggles joined by a loop, and an A/BA crossover
  on the loop's private side lets the agent cross the edge (read with the gadget reflected: the crossing is the
  always-traversable 1-toggle, the loop part is blocked only while the agent is across). The agent moves along a
  spanning tree of the dual graph. Needed gadgets: PL2T (have it, 6 doors), CL2T (from PL2Ts by their Lemma 8, or a
  direct door gadget still to be found), A/BA crossover (2 CL2Ts), edge and vertex gadgets (their Figs. 17-19).
- **Lean work this needs:** a tile framework for open/close floors with a theorem that tile-local traversals
  compose (about 2,000 lines); kernel checks of the small door tiles; the NCL simulation argument with invariants
  for partly traversed loops and crossovers; the layout from the plane word with a dual spanning tree; polynomial
  time. Estimate 10,000-15,000 lines. The all-closed start remains open research.

### M10 plan (design fixed on 2026-12-22)

Target: `PolyTimeReducible encBits encDrawnETRInv ETR DrawnPlanarETRInv`, by three reductions.

0. **ETR to single terms.** Copy the library's private `etr_reduces_realSingleEquation` from public lemmas
   (`formulaWordEquation_polyTime`, `mem_ETR_iff_ofWord`, `formulaWordEquation_eval_zero_iff`,
   `encTerm_mem_RealSingleEquation`). The term has dimension `L` = word length; `Term.toPolynomial_bounds` gives
   degree <= L and coefficient norm <= 2^L.
1. **Ball theorem.** F = t.toPolynomial^2 >= 0, degree <= ell = 2L+1 (ell+1 even), norm <= 2^(2L).
   `exists_mem_coordinateRootGrid_of_isClopen` with C = the whole zero set gives a zero whose coordinates are roots of
   nonzero integer polynomials of norm <= 2^E, E = `parametricCoordinateCoeffNormExponent L ell (2L)`; Cauchy bound
   |root| <= norm. Bound every subterm value by (2M)^size. Choose k = explicit polynomial in L with
   eps = 2^(-2^k) making all scaled values eps*v lie in [-1/8, 1/8].
2. **Stack machine, no child computation.** Tokens tau_0..tau_{L-1}; variables S[j][k] (state after processing
   tokens j..L-1 right to left, slot k < L+1). Step j relates S[j] to S[j+1]: push constant / variable, or
   add / mul of slots 0 and 1, all other slots shifted (copies). S[L][*] free (garbage = 0 in completeness), S[0][0] = 0.
   Soundness by induction on the term, like the library's `evalTokenStack_tokens`.
3. **To ETR-INV, [AAM18] verbatim, ranges re-checked by exact interval arithmetic** (script in the scratchpad):
   value x is represented by 7/8 + eps*x; shifted addition (helper in [13/8, 15/8]); shifted multiplication via
   a product of factors in [7/8, 9/8]; product by polarisation; square by 1/(x-1/4) - 1/(x+3/4) = 1/(x^2+x/2-3/16);
   eps built by repeated squaring from 1/16. Every intended value in [1/2, 2]. Soundness is pure algebra
   (inversions force nonzero values), completeness carries the ranges. Constraint language: a list of atoms
   `one a | addLe a b c | addGe a b c | mulLe a b | mulGe a b`; gadgets are atom lists over local names.
4. **Planarisation [LMM18], own tiles.** Rows = variables, columns = atoms, three sub-columns per atom. A wire for
   each distinct variable of the atom starts at its row (tap) and runs down to the atom below the last row,
   crossing all lower rows. Tiles: pass (row copy by two inversions), tap (row copy and wire start), cross (exact
   crossing = four half-crossings: x+y<=s, s<=x'+y, x'+y'<=s and mirror images; values <= 2 keep s <= 4).
   Uniform tiles: same number of local variables and of atoms of each type (padding with dummy atoms on two dummy
   variables), so vertex numbers and bars are arithmetic, as in `Doors/Coloring/Grid.lean`.
5. Polynomial time of every step; then Theorem 6.7 without hypothesis, Challenge file and audit.

## 9. The two assumed hardness results (M7 and M10, requested by the author on 2026-12-22)

Both are proved, so no theorem has a hypothesis left. Theorems 5.9, 5.11 and Remark 5.10 lost theirs in M6,
Theorem 6.7 in M10. Both problems take a drawing
as part of the input. A reduction can output the drawing it constructs, so the general planar drawing
algorithm of [NR04] does not have to be formalized.

**A (M7). `NPHard encDrawnGraph DrawnPlanarThreeColoring`.** **Done** in `lean/Doors/Coloring`, by a
reduction from 3-Coloring that draws vertices as rows and edges as columns. The original idea: start from `DrawnPlanarThreeSATThree_npHard` or
`ThreeColoring_npComplete`, both proved in the library, and replace crossings by the crossover gadget
behind [GJ79]. The gadget is a finite check; the work is the drawing. Looks feasible.

**B (M10). `ExistsRHard encDrawnETRInv DrawnPlanarETRInv`.** **Done** in `lean/Doors/ETR`, following the M10 plan
of section 8; the bound on the size of a solution comes from the library's critical-point results. The original note:
the chain is ETR to ETR-INV [AAM18] to
Planar-ETR-INV* [LMM18]. The first step is the hard one: values must be squeezed into [1/2, 4], which
needs a bound on the size of some solution of a solvable system, from quantitative real algebraic
geometry. The library has related material for ETR in PSPACE; whether it yields this bound is not
checked. Intermediate goal if B gets stuck: assume only that bound, or only the hardness of ETR-INV.
