import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost161
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x431b13) = (0) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x431b13 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[161]?.getD #[]) = true := by decide +kernel

theorem checked161 : computedScore 0x431b13 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (0) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B161 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B161 Erdos23Certificate87To88Core.tags161 Erdos23Certificate87To88Core.tagsOK161 Erdos23Certificate87To88Core.labelsOK161, Erdos23Certificate87To88Core.taggedValue161]
  decide +kernel

end Erdos23Certificate87To88
