import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost213
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x208473) = (-112702707901693605045772800) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x208473 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[213]?.getD #[]) = true := by decide +kernel

theorem checked213 : computedScore 0x208473 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-112702707901693605045772800) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B213 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B213 Erdos23Certificate87To88Core.tags213 Erdos23Certificate87To88Core.tagsOK213 Erdos23Certificate87To88Core.labelsOK213, Erdos23Certificate87To88Core.taggedValue213]
  decide +kernel

end Erdos23Certificate87To88
