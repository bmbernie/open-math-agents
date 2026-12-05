import FlagReplayGramSymmetry
import Mathlib.Data.Nat.Basic

namespace Erd23Core

def packedFlagValue (d width : Nat) (bias : Int) (row a : Nat) : Int :=
  ((row >>> (width * (a % d))) &&& (2 ^ width - 1) : Nat) - bias

def checkPackedFlagSign (d width : Nat) (bias : Int) (row : Nat)
    (auto : List (Fin k)) (s : Int) : Bool :=
  (List.range d).all fun a => if canonicalCode k a then
    decide (packedFlagValue d width bias row (relabelPair auto a) =
      s * packedFlagValue d width bias row a) else true

theorem checkFlagSign_eq_packed {d size width : Nat} (hd : 0 < d)
    (values : Array Int) (ranks : Array Nat) (bias : Int) (row : Nat)
    (same : ∀ a : Fin d, indexedFlagValue d size values ranks a =
      packedFlagValue d width bias row a)
    (auto : List (Fin k)) (s : Int) :
    checkFlagSign d size values ranks auto s = checkPackedFlagSign d width bias row auto s := by
  have value_eq (a : Nat) :
      indexedFlagValue d size values ranks a = packedFlagValue d width bias row a := by
    have finite := same ⟨a % d, Nat.mod_lt _ hd⟩
    simpa only [indexedFlagValue, packedFlagValue, Nat.mod_mod] using finite
  simp only [checkFlagSign, checkPackedFlagSign, value_eq]

end Erd23Core
