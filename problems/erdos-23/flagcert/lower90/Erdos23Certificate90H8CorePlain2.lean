import Erdos23Certificate90H8CoreAutos2
import FlagReplayPlainOrbitProof

namespace Erdos23Certificate90H8Core

open Erdos23Enumeration

def fastPlain2 (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8)) : ℤ :=
  Erd23Core.plainOrbitFromTags tags 0 5 autos2.length (data2 B)

theorem fastPlain2_eq (B : AdjMatrix 8) (tags : List (Erd23Core.RootTag 8))
    (verified : Erd23Core.checkFootprintTags B 5 tags = true) :
    fastPlain2 B tags = tg2 B tags := by
  have autos : autos2 = compactRootLists (matrix 5 0) 5 (matrix 5 0) := by
    rw [autOK2, core_matrix, ← degreePrunedRoots_eq]
    exact core_rootsWith _ _ _
  exact core_plainEdgeOrbit_eq B 0 tags autos2 verified autos _ _ _ _

end Erdos23Certificate90H8Core
