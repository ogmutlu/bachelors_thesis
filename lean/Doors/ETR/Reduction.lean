import Doors.ETR.StageBPoly

/-!
# Planar-ETR-INV* is ∃ℝ-hard

The reduction from ETR: the library's compiler turns an ETR word into a term with a real zero; the arithmetic half
turns the term into atoms with values in `[1/2, 2]`; the planar half lays the atoms out on a grid with a drawing.
-/

namespace Doors.ETR

open Cslib.Complexity Cslib.Logic.RealArithmetic Turing.MultiTapeTM StageA StageB

/-- **The reduction** from ETR to Planar-ETR-INV* with a drawing. -/
noncomputable def toPlanar (w : List Bool) : DrawnETRInv := stageB (stageA (etrTerm w))

theorem toPlanar_iff (w : List Bool) : w ∈ ETR ↔ toPlanar w ∈ DrawnPlanarETRInv := by
  rw [mem_ETR_iff_termZero]
  constructor
  · intro h
    obtain ⟨v, hv, hA⟩ := stageA_complete h
    exact stageB_complete hv hA
  · intro h
    obtain ⟨x, hx⟩ := stageB_sound h
    exact stageA_sound hx

theorem computable_toPlanar : ComputableInPolyTime toPlanar encBits encDrawnETRInv :=
  computable_stageB.comp (computable_stageA.comp (formulaWordEquation_polyTime true))

/-- **Planar-ETR-INV\* is `∃ℝ`-hard**, also when the drawing is part of the input. -/
theorem drawnPlanarETRInv_existsRHard : ExistsRHard encDrawnETRInv DrawnPlanarETRInv :=
  ⟨toPlanar, computable_toPlanar, toPlanar_iff⟩

end Doors.ETR
