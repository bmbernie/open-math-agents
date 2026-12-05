import FlagReplayCore

namespace Erd23Core

def gramPairBank (A : Matrix h) (root : List (Fin h)) :
    List ((Fin h × Fin h) × Nat) :=
  let outer := outside root
  let pairs := outer.flatMap fun x => (outer.filter (fun y => decide (x < y))).map fun y => (x,y)
  pairs.map fun p => (p,pairCode A root p)

def halfWeighted (key : α → α → β) (weight : α → α → Int) : List α → List (β × Int)
  | [] => []
  | a :: tail =>
    (key a a, weight a a) ::
      (tail.map fun b => (key a b, 2 * weight a b)) ++ halfWeighted key weight tail

def canonicalMomentPair (a b : Nat) : Nat × Nat := (min a b, max a b)

def halfOrbitGramRoots (n : Nat) (B : Matrix h) (k : Nat) (reps : List (List (Fin h)))
    (coeff : Nat → Nat → Int) : Int :=
  let weighted := reps.flatMap fun root =>
    halfWeighted (fun a b => canonicalMomentPair a.2 b.2)
      (fun a b => pairFactor n h root.length 2 (pairUnion a.1 b.1)) (gramPairBank B root)
  let remaining := h-(k+4)
  (descFactorial remaining remaining : Int) * (4 * weightedScore weighted
    (fun (a,b) => coeff a b) 8 (fun (a,b) => 31*a+b))

end Erd23Core
