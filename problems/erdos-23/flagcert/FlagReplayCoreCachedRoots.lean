import FlagReplayCore

namespace Erd23Core

def extendRoots (A : Matrix h) (P : Matrix (k + 1))
    (tails : List (List (Fin h))) : List (List (Fin h)) :=
  tails.flatMap fun tail => ((List.finRange h).filter (allowedHead A P tail)).map (· :: tail)

def plainFromRoots (roots : List (List (Fin h))) (k : Nat)
    (rows : List (Nat × (List (Fin h) → Int))) : Int :=
  let remaining := h - (k + 2)
  (roots.map fun root => (rows.map fun (w,row) =>
    (w : Int) * (descFactorial remaining remaining : Int) * row root).sum).sum

end Erd23Core
