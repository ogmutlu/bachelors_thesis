# The thesis in Lean

Every theorem below is proved without `sorry` and uses only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). P, NP and PSPACE are the classes of [complexitylib](https://github.com/cslib-community/complexitylib),
defined by Turing machines.

## Where to find what

| Thesis | Lean name (in `Doors/Statements.lean`) | Remark |
|---|---|---|
| Lemma 3.2 | `doorPlacement_mem_NP` | |
| Theorem 3.5 | `doorPlacement_npComplete` | from another planar 3-SAT variant |
| Remark 3.6 | `axisDoorPlacement_npComplete` | |
| Theorem 3.8 | `squaredDoorPlacement_mem_P` | |
| Remark 3.9 | `twoOptionPlacement_mem_P` | interference must be decidable in polynomial time |
| Lemma 4.3 | `majority_satisfies` | |
| Lemma 4.4 | `reaches_flipping_differences` | |
| Theorem 4.5 | `twoSatReconfiguration_mem_P` | |
| Corollary 4.6 | `squaredDoorReconfiguration_mem_P` | |
| Theorem 4.8 | `variableFlipTwoSat_mem_P` | shorter proof from Theorem 4.5 |
| Corollary 4.9 | `squaredDoorReplacement_mem_P` | |
| Remark 4.10 | `twoOptionReplacement_mem_P` | as Remark 3.9 |
| Lemma 4.12 | `doorReplacement_mem_PSPACE` | |
| Theorem 4.15 | `doorReplacement_pspaceComplete` | repaired AND gadget |
| Corollary 4.16 | `doorReconfiguration_pspaceComplete` | |
| Remark 4.17 | `axisDoorReplacement_pspaceComplete` | |
| Lemma 5.2 | `Motion.pushOpenDoors_mem_NP` | |
| Theorem 5.9 | `Motion.pushOpenDoors_npComplete` | from SAT, with other gadgets |
| Remark 5.10 | `Motion.pushOpenDoors_legal_npComplete` | |
| Theorem 5.11 | `Motion.pushPullOpenDoors_npComplete` | |
| Section 5.2 | `Motion.pullOpenDoors_mem_NP` | |
| Source of Theorem 5.9 | `Motion.planarThreeColoring_npHard` | with a drawing in the input |
| Lemma 6.4 | `Real.realTriangularDoorPlacement_mem_existsR` | |
| Source of Theorem 6.7 | `Real.planarETRInv_existsRHard` | with a drawing in the input; from ETR, see below |
| Theorem 6.7 | `Real.realTriangularDoorPlacement_existsRComplete` | |

The proof that Planar-ETR-INV* is ∃ℝ-hard (`Doors/ETR/`) is not the one of [AAM18, LMM18]. It has two halves. The
arithmetic half evaluates the ETR term with a stack of variables `7/8 + εx`, where `ε = (1/16)^(2^K)` comes from a chain
of squarings; a bound on the size of some solution (`Ball.lean`, `Bound.lean`) makes `ε` small enough that all values
stay in `[1/2, 2]`. The planar half puts the resulting constraints on a grid: one row per variable, three columns per
constraint, and crossing tiles built from inequalities only.

Answers to open questions are in `Doors/Open/Statements.lean`; see `../OPEN_QUESTIONS.md`. The membership of the
Open/Close variants in PSPACE (`Doors/Open/PSpace.lean`) is Savitch's search over the cell of the agent and the
states of the doors, written as a bit word: one bit per cell of the bounding box and one bit per door.

**Not formalized:** Theorem 5.4 and Lemmas 5.5-5.8 (the gadgets of Chapter 5), and the gadgets of Chapter 6 as drawn. The
theorems that use them are proved with other gadgets.

## What to check by hand

Lean checks the proofs, but not whether the definitions say what the thesis means. These files matter:
`Doors/Geometry.lean`, `Placement.lean`, `Motion.lean`, `Triangles.lean`, `Problems.lean`, `Hypotheses.lean` and
`Open/Problems.lean`.

## Commands

```
lake build                                            # build everything
lake comparator --config Challenge/chapter3.json      # also chapter4, chapter5, chapter6, chapterOpen
```

The files in `Challenge/` contain only the statements. The comparator checks that the proofs prove exactly these.
