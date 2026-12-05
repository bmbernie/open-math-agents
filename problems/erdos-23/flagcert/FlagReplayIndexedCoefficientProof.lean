import FlagReplayIndexedCoefficient
import FlagReplayPackedCoefficient
import Mathlib.Data.Nat.Basic

namespace Erd23Core

theorem indexedPackedCoefficient_eq {d : Nat} (positive : 0 < d) (size width : Nat)
    (offset : Int) (rows : Nat → Int) (ranks : Nat → Nat)
    (rowArray : Array Int) (rankArray : Array Nat)
    (rowOK : ∀ i < size, rows i = rowArray[i]?.getD 0)
    (rankOK : ∀ i < d, ranks i = rankArray[i]?.getD size) :
    indexedPackedCoefficient d size width offset rows ranks =
      signedPackedCoefficient d size width offset rowArray rankArray := by
  funext a b
  unfold indexedPackedCoefficient signedPackedCoefficient
  simp only [rankOK _ (Nat.mod_lt _ positive)]
  let i := rankArray[a % d]?.getD size
  let j := rankArray[b % d]?.getD size
  change (if i < size && j < size then (((rows i) >>> (width*j)) % ((2 : Int)^width)) - offset else 0) =
    (if i < size && j < size then (((rowArray[i]?.getD 0) >>> (width*j)) % ((2 : Int)^width)) - offset else 0)
  by_cases hi : i < size
  · rw [rowOK _ hi]
  · simp [hi]

end Erd23Core

