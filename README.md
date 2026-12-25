# On the Computational Complexity of Doors

My bachelor's thesis at KIT (2024) and its formalization in Lean 4 (2026).

The [thesis](On_the_Computational_Complexity_of_Doors.pdf) studies puzzles about doors on a floor plan:

| Problem | Result |
|---|---|
| Place doors so that they don't interfere | NP-complete, but in P for doors that open as squares |
| Rearrange already placed doors so that they don't interfere | PSPACE-complete, but in P for doors that open as squares |
| Find a path by pushing, or by pushing and pulling, doors open | NP-complete |
| Place triangular doors that can shift and rotate | ∃ℝ-complete |

## Formalization

All of these results are proved in Lean, without `sorry` and using only Lean's standard axioms. The formalization also
answers questions that the thesis left open. For example, finding a path is still NP-complete if doors can only be
pulled open, or if they can only be pushed but may also be closed again.

It also showed that two constructions in the thesis don't work as drawn. The theorems still hold, and the Lean proofs
use repaired or different constructions.

This is an autoformalization: an AI agent wrote the Lean code, and I decided how to state and repair the results.

- [`lean/README.md`](lean/README.md): which Lean theorem belongs to which result, and what to check by hand
- [`OPEN_QUESTIONS.md`](OPEN_QUESTIONS.md): what is now known about the open questions
- [`THESIS_CORRECTIONS.md`](THESIS_CORRECTIONS.md): corrections to the thesis
