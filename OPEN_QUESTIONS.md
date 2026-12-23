# Open questions of the thesis: what we know now

"Lean" means proved in `lean/Doors/Open/Statements.lean`. "Paper" means an argument or computer check that is not
formalized.

| Problem | Thesis | Now | Status |
|---|---|---|---|
| Pull-Open-Doors | in NP | **NP-complete** | Lean |
| ... legal placement, squared or circular doors | - | **in P** | Lean |
| Push-Open/Close-Doors | in PSPACE | **NP-complete** | Lean |
| Pull-Open/Close-Doors, legal placement, squared or circular doors | - | **in P** | Lean |
| Pull-Open/Close-Doors | in PSPACE | **PSPACE-complete** if the input says which doors are open at the start | membership: Lean; hardness: paper |
| Push/Pull-Open/Close-Doors | in PSPACE | **PSPACE-complete** under the same condition | membership: Lean; hardness: paper |
| Real placement, squared and circular doors | in ∃ℝ | probably ∃ℝ-complete | gadget tests only |

## The rule for closing

The thesis does not say when an agent can close a door. All results on closing use this rule, the mirror image of the
rule for opening. The author confirmed on 2026-12-22 that it is the intended rule. The open door stands on a border b of its opening cell.

- An agent in the opening cell can **pull** it shut.
- An agent on the other side of b can **push** it shut, if b is not a wall.
- No other door may stand on the threshold.

The rule matters. If an agent in the opening cell could *push* the door shut, one door would be enough to refute the
conjecture of the thesis that closing does not help in the push version.

## Closing doors

- **Push only:** closing never helps (Lean, `push_closing_useless`). A door can only be pushed shut from the other side
  of the border on which it stands, so the agent has already been on both sides of the border that becomes free.
- **Pull only, legal placement:** closing does not help either (Lean, `pull_closing_useless`).
- **Pull only, arbitrary placement:** closing can help (Lean, `pull_closing_helps`): two doors can swing onto the two
  sides of one wall, and shutting one makes room for the other. The example has 3 doors on a 3×3 floor, see
  `lean/Doors/Open/Example.lean`.

## PSPACE-completeness (paper)

This floor gadget has two separate tunnels, a-b and d-g. After one is crossed, the other is blocked until the agent
goes back through the first one.

```
+---+---+
| a :   |     Door 1 opens upwards and swings onto the border marked ":".
+---+-1-+
|   2   |     Door 2 opens to the right and swings onto the threshold of door 1.
+   +---+
|   3 b |     Door 3 opens to the left and swings onto the wall marked "###".
+###+---+
|   3'g |     The lower tunnel is the mirror image, so doors 3 and 3' share this wall.
+   +---+
|   2'  |
+---+-1'+
| d :   |
+---+---+
```

It is equivalent to the *locking 2-toggle*, for pull-only and for push/pull agents: `checks/locking_toggle.py` checks
all states, in both directions of the simulation, and all four control gadgets fail as they should. One-player
motion planning with planar systems of locking 2-toggles is PSPACE-complete:
[Demaine, Hendrickson, Lynch, Theorem 10](https://arxiv.org/pdf/1812.03592). Membership in PSPACE is the argument of
Section 5.2 of the thesis. It is proved in Lean for all three Open/Close variants, both with all doors closed at the
start and with the doors that are open at the start given in the input (`pushOpenCloseDoors_mem_PSPACE'`,
`pullOpenCloseDoors_mem_PSPACE'`, `pushPullOpenCloseDoors_mem_PSPACE'`, `openCloseDoorsFrom_mem_PSPACE`; the proof is
Savitch's search over the position of the agent and the states of the doors, in `lean/Doors/Open/PSpace.lean`).

**What is missing for floors on which all doors start closed.** The cited reduction needs some toggles that have
already been crossed once, so some doors are open at the start. Two separate tunnels block each other only through an
open door on a shared wall, so this gadget cannot start in that state with all doors closed.

**Not studied:** Push/Pull-Open/Close-Doors with legal placements.

## Real placement with squared and circular doors

Model: like Definition 6.3, but a rotating door turns about the midpoint of its threshold. One side of the door is then
a straight line through the centre of rotation, which is what the multiplication gadget needs. The gadgets for
x·y ≥ 1, x·y ≤ 1 and x + y ≤ z, built only from squared or only from circular doors, are right on all tested values
(225, 225 and 512 cases per shape, `checks/real_placement.py`).

This is a test and not a proof. Still open: a layout that connects the gadgets, x + y ≥ z, and a formal definition of the
two problems. If only shifts are allowed, squared doors give linear conditions, so that version is in NP.

## Literature

A short web search found no earlier result on Pull-Open-Doors or the Open/Close variants. It was not exhaustive.
