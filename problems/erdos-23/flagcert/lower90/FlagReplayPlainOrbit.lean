import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots

namespace Erd23Core

def plainOrbitFromTags (tags : List (RootTag h)) (word k multiplicity : Nat)
    (rows : List (Nat × (List (Fin h) → Int))) : Int :=
  let remaining := h - (k+2)
  ((taggedRepresentatives tags word).map fun root => (multiplicity : Int) *
    (rows.map fun (w, row) => (w : Int) * (descFactorial remaining remaining : Int) * row root).sum).sum

end Erd23Core
