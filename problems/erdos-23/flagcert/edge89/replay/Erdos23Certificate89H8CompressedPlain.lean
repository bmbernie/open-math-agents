import Erdos23Certificate89H8CoreBridge
import FlagReplayEdgeFootprints

namespace Erdos23Certificate89H8

open Erdos23Enumeration

def compressedBlock27 (B : AdjMatrix 8) : Int :=
  Erdos23Certificate89H8Group57.group.evaluate B (degreePrunedRootSource B 5 0x3) +
    (Erdos23Certificate89H8Group58.group.evaluate B (degreePrunedRootSource B 5 0xec) +
      (edgeScoreOnEdgelessFootprints B 5 55047983362218000000000000 (-1) 20 (-178) + 0))

theorem block27_eq_compressed (B : AdjMatrix 8) : block27 B = compressedBlock27 B := by
  have group_eq :
      Erdos23Certificate89H8Group59.group.evaluate B (degreePrunedRootSource B 5 0) =
        Erd23Core.plainScore B (Erd23Core.matrix 5 0)
          [(55047983362218000000000000,
            fun r => Erd23Core.edgeTerm B r (Erd23Core.matrix 5 0) (-1) 20 (-178))] := by
    unfold Erdos23Certificate89H8Group59.group
    apply core_plainScore
    intro r
    rfl
  unfold block27 compressedBlock27
  rw [group_eq, plainScore_emptyEdge_eq]

end Erdos23Certificate89H8
