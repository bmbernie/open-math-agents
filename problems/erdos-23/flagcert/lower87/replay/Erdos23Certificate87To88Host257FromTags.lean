import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost257
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x4104073) = (0) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x4104073 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[257]?.getD #[]) = true := by decide +kernel

theorem checked257 : computedScore 0x4104073 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (0) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B257 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B257 Erdos23Certificate87To88Core.tags257 Erdos23Certificate87To88Core.tagsOK257 Erdos23Certificate87To88Core.labelsOK257, Erdos23Certificate87To88Core.taggedValue257]
  decide +kernel

end Erdos23Certificate87To88
