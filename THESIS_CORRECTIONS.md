# Corrections for the thesis

Found while formalizing the thesis in Lean. Page numbers are the printed ones (PDF page = printed page + 8).
None of these changes a theorem, except for the added assumption in Remarks 3.9 and 4.10.

## 1. Two gadgets that do not work as drawn

### AND gadget: Theorem 4.15, Fig. 4.5 and 4.6 (p. 24-25)

The text says "The fixed sides of the doors do not matter here" (p. 25). They do. In grid units the drawn
thresholds are A = [0,4] at y=0, B = [6,10] at y=0 and C = [3,7] at y=5. If A opens up with its hinge at (0,0) and C
opens down with its hinge at (7,5), the hinges are √74 ≈ 8.6 apart, but the radii add up to only 8. So C can face
inward together with A alone, and the gadget behaves like an OR.

**Repair:** A = [0,4] at y=0, **B = [5,9] at y=2, C = [2,6] at y=5**. All thresholds stay axis-parallel with length 4,
so Remark 4.17 still holds. Both facts are proved in Lean (`lean/Doors/Gadgets/And.lean`: `thesis_and_fails`,
`and_forces`, `and_allows`), and the Lean proof of Theorem 4.15 uses the repaired gadget.

### Gadget for z ≥ x + y: Theorem 6.7, Fig. 6.5 (p. 45-47)

It accepts x = y = z = 4, although 4 + 4 > 4: the two pushers touch the addition triangle only near its sharp corners
and slip past them for larger values.

**Repair:** slide the whole y gadget 8 drawing units to the right and the whole x gadget 8 units up. On all 512 tested
triples (x, y, z) the repaired gadget is right; the original is wrong on 364. This is a test and not a proof: the Lean
proof of Theorem 6.7 uses other gadgets.

## 2. Arguments that need a change

| Place | Problem | Correction |
|---|---|---|
| Remark 3.9 (p. 15), Remark 4.10 (p. 21) | False for shapes whose interference is hard to decide | Add: "and interference between two placed doors can be checked in polynomial time" |
| Theorem 4.8 (p. 20), "t is satisfying" | Missing case: a clause (l ∨ l') in which ¬l appears in G' | Then l' is in G' as well, because of the implication edge ¬l → l' |
| Lemma 5.2 (p. 30) | The verifier does not check the border onto which a door swings | It must also check that no other door occupies this border |
| Lemma 6.4 (p. 42), formula | `Shifted` and `Rotated` stand inside conjunctions over i ≠ j, so they vanish for n = 1 or m = 1 | Give them their own conjunctions over all i |
| Lemma 6.4 (p. 42), formula | `Rotated(t'_{r,i}, t_{r,j})` | `Rotated(t'_{r,i}, t_{r,i})` |
| Lemma 6.4 (p. 43), `InteriorDisjoint` | Accepts two identical triangles: no edges cross and no corner is inside the other triangle | Two triangles have disjoint interiors iff a line through one of the six sides separates them |

## 3. Slips

| Place | Written | Should be |
|---|---|---|
| Definition 2.3, TQBF (p. 7) | "Is there an assignment s which satisfies the formula" | "Is the formula true?" A closed formula has no free variables |
| Theorem 3.5, converse (p. 13) | downwards means false, upwards means true; yet all-false doors open upwards | Swap true and false in this sentence, to match Fig. 3.4 |
| Theorem 3.8 (p. 14) | true/true interference gives the clause (¬x_i ∨ x_j), and "d_j must open to the side true" | (¬x_i ∨ ¬x_j), and "to the side false" |
| NCL, legal configurations (p. 21) | the weights "sum up to c_v" | the weights sum up to **at least** c_v |
| Door XOR gadget (p. 35) | "the agent can continue to D" | "to E" |
| Door NAND-1 gadget (p. 35) | paths N-S and W-E | paths N-W and S-E, as in Fig. 5.10 and Lemma 5.7 |
| Block gadget (p. 39) | after B-C, future A-B traversals are not possible | A-B is still possible after B-C; this does no harm in the reduction |

## 4. Sentences that new results make outdated

See `OPEN_QUESTIONS.md`.

- p. 39, "where we also allow the agent to close doors": state the rule. An open door can be pulled shut from the cell it
  opens into, and pushed shut from the other side of the border on which it stands, unless that border is a wall. No
  other door may stand on the threshold.

- p. 39, "It is open, whether it is also hard for NP" (Pull-Open-Doors): it is NP-complete.
- p. 39 and p. 51, "We suspect that Push-Open/Close-Doors could be NP-complete": proved, for the closing rule stated there.
