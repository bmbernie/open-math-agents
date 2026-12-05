import Init

namespace Erd23Core

/-- A radix row contains the exact coefficients translated by the same offset. -/
def signedPackedCoefficient (d size width : Nat) (offset : Int) (rows : Array Int)
    (ranks : Array Nat) (a b : Nat) : Int :=
  let i := ranks[a % d]?.getD size
  let j := ranks[b % d]?.getD size
  if i < size && j < size then
    (((rows[i]?.getD 0) >>> (width * j)) % ((2 : Int)^width)) - offset
  else 0

end Erd23Core
