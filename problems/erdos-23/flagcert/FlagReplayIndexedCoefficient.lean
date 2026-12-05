import Init
namespace Erd23Core

def indexedPackedCoefficient (d size width : Nat) (offset : Int) (rows : Nat → Int)
    (ranks : Nat → Nat) (a b : Nat) : Int :=
  let i := ranks (a%d)
  let j := ranks (b%d)
  if i < size && j < size then (((rows i) >>> (width*j)) % ((2 : Int)^width)) - offset
  else 0

end Erd23Core
