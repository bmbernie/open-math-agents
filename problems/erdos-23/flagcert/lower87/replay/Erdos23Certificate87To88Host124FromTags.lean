import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost124
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x2010713) = (0) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x2010713 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[124]?.getD #[]) = true := by decide +kernel

theorem checked124 : computedScore 0x2010713 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (0) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B124 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B124 Erdos23Certificate87To88Core.tags124 Erdos23Certificate87To88Core.tagsOK124 Erdos23Certificate87To88Core.labelsOK124, Erdos23Certificate87To88Core.taggedValue124]
  decide +kernel

end Erdos23Certificate87To88
