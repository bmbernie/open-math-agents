import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost132
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x8100713) = (0) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x8100713 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[132]?.getD #[]) = true := by decide +kernel

theorem checked132 : computedScore 0x8100713 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (0) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B132 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B132 Erdos23Certificate87To88Core.tags132 Erdos23Certificate87To88Core.tagsOK132 Erdos23Certificate87To88Core.labelsOK132, Erdos23Certificate87To88Core.taggedValue132]
  decide +kernel

end Erdos23Certificate87To88
