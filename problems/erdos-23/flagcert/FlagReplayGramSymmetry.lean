import FlagReplayCore

namespace Erd23Core

def indexedFlagValue (d size : Nat) (values : Array Int) (ranks : Array Nat) (a : Nat) : Int :=
  values[ranks[a%d]?.getD size]?.getD 0

def canonicalCode (k a : Nat) : Bool :=
  decide (a / 2 / 2^k ≤ a / 2 % 2^k)

def liveCode (k d a : Nat) : Bool :=
  decide (a < d) && canonicalCode k a

def checkFlagSign (d size : Nat) (values : Array Int) (ranks : Array Nat)
    (auto : List (Fin k)) (s : Int) : Bool :=
  (List.range d).all fun a => if canonicalCode k a then decide (
    indexedFlagValue d size values ranks (relabelPair auto a) =
      s * indexedFlagValue d size values ranks a) else true

def checkGramSymmetry (d size : Nat) (vectors : List (Nat × Array Int))
    (ranks : Array Nat) (autos : List (List (Fin k))) : Bool :=
  autos.all fun auto => vectors.all fun (_, values) =>
    checkFlagSign d size values ranks auto 1 || checkFlagSign d size values ranks auto (-1)

def shortcutOrbit (d : Nat) (autos : List (List (Fin k))) (coeff : Nat → Nat → Int)
    (a b : Nat) : Int :=
  if liveCode k d a && liveCode k d b then (autos.length : Int) * coeff a b else orbitCoefficient autos coeff a b

end Erd23Core

