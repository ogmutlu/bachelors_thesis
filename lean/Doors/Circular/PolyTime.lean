import Doors.Circular.Conflict
import Doors.Squared.Theorems

/-!
# The interference test for circular doors runs in polynomial time
-/

namespace Doors

open Cslib.Complexity Turing.MultiTapeTM

/-- Encoding of the coefficients. -/
abbrev encLegData : LegData ↪ List Bool :=
  encProd encIntPoint (encProd encIntPoint (encProd encIntBin (encProd encIntBin encIntBin)))

/-- Encoding of quarter disks. -/
abbrev encQuarter : Quarter ↪ List Bool := encProd encIntPoint (encProd encIntPoint encIntPoint)

@[fun_prop]
theorem computable_legHolds : ComputableInPolyTime (fun x : LegData × (ℤ × ℤ) => legHolds x.1 x.2)
    (encProd encLegData encIntPoint) encBool := by
  unfold legHolds; polytime

@[fun_prop]
theorem computable_crossing :
    ComputableInPolyTime crossing encIntPoint (encList encIntPoint) := by
  unfold crossing; polytime

@[fun_prop]
theorem computable_legCandidates :
    ComputableInPolyTime legCandidates encLegData (encList encIntPoint) := by
  unfold legCandidates; polytime

@[fun_prop]
theorem computable_legTest : ComputableInPolyTime legTest encLegData encBool := by
  unfold legTest; polytime

@[fun_prop]
theorem computable_legData : ComputableInPolyTime legData
    (encProd (encProd encIntPoint encIntPoint) encQuarter) encLegData := by
  unfold legData; polytime

@[fun_prop]
theorem computable_lensTest :
    ComputableInPolyTime lensTest (encProd encQuarter encQuarter) encBool := by
  unfold lensTest; polytime

@[fun_prop]
theorem computable_quarterTest :
    ComputableInPolyTime quarterTest (encProd encQuarter encQuarter) encBool := by
  unfold quarterTest; polytime

@[fun_prop]
theorem computable_toQuarter :
    ComputableInPolyTime toQuarter (encProd encThreshold encOrientation) encQuarter := by
  unfold toQuarter; polytime

@[fun_prop]
theorem computable_circleConflict : ComputableInPolyTime circleConflict
    (encProd (encProd encThreshold encOrientation) (encProd encThreshold encOrientation))
    encBool := by
  unfold circleConflict; polytime

end Doors
