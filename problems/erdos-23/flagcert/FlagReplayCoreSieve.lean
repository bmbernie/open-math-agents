import FlagReplayCore

namespace Erd23Core

def subsets (k : Nat) (xs : List α) : List (List α) :=
  match k, xs with
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x :: tail => ((subsets k tail).map (x :: ·)) ++ subsets (k+1) tail

def degreeFingerprint (A : Matrix h) (vertices : List (Fin h)) : Nat :=
  (vertices.map fun v => 9 ^ (vertices.countP (A v))).sum

def patternFingerprint (P : Matrix k) : Nat :=
  degreeFingerprint P (List.finRange k)

def fingerprintBank (A : Matrix h) (k : Nat) : List Nat :=
  (subsets k (List.finRange h)).map (degreeFingerprint A)

def zeroSieve (A : Matrix h) (P : Matrix k) : Bool :=
  (fingerprintBank A k).contains (patternFingerprint P)

end Erd23Core
