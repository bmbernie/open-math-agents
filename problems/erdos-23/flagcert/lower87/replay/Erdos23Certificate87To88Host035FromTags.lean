import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost035
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x20844b) = (-897179497990407765114508800) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x20844b FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[35]?.getD #[]) = true := by decide +kernel

theorem checked35 : computedScore 0x20844b < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-897179497990407765114508800) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B35 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B35 Erdos23Certificate87To88Core.tags35 Erdos23Certificate87To88Core.tagsOK35 Erdos23Certificate87To88Core.labelsOK35, Erdos23Certificate87To88Core.taggedValue35]
  decide +kernel

end Erdos23Certificate87To88
