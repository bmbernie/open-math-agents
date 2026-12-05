import FlagReplayGramHalf
import FlagReplayGramSymmetry

namespace Erd23Core

def hitBoth (x : Fin h) (p : Fin h × Fin h) : Bool :=
  (x == p.1) || (x == p.2)

def hitWeight (x : Fin h) (entry : (Fin h × Fin h) × Int) : Int :=
  if hitBoth x entry.1 then entry.2 else 0

def sq (x : Int) : Int := x*x

def gramSquareBank (bank : List ((Fin h × Fin h) × Int)) (f₂ f₃ f₄ : Int) : Int :=
  f₄ * sq (bank.map Prod.snd).sum +
    (f₃ - f₄) * ((List.finRange h).map fun x => sq (bank.map (hitWeight x)).sum).sum +
    (f₂ - 2*f₃ + f₄) * (bank.map fun a => sq a.2).sum

def gramSquareRoot (n : Nat) (B : Matrix h) (root : List (Fin h))
    (d size : Nat) (rows : List (Nat × Array Int)) (ranks : Array Nat) : Int :=
  let bank := gramPairBank B root
  let factor := pairFactor n h root.length 2
  (rows.map fun (wt,values) =>
    (wt : Int) * gramSquareBank
      (bank.map fun (p,a) => (p,indexedFlagValue d size values ranks a))
      (factor 2) (factor 3) (factor 4)).sum

def gramSquareScore (n : Nat) (B : Matrix h) (k d size autos : Nat) (roots : List (List (Fin h)))
    (rows : List (Nat × Array Int)) (ranks : Array Nat) : Int :=
  let remaining := h-(k+4)
  (descFactorial remaining remaining : Int) * 4 * autos *
    (roots.map fun root => gramSquareRoot n B root d size rows ranks).sum

end Erd23Core
