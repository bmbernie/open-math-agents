import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost245
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x4080873) = (0) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x4080873 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[245]?.getD #[]) = true := by decide +kernel

theorem checked245 : computedScore 0x4080873 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (0) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B245 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B245 Erdos23Certificate87To88Core.tags245 Erdos23Certificate87To88Core.tagsOK245 Erdos23Certificate87To88Core.labelsOK245, Erdos23Certificate87To88Core.taggedValue245]
  decide +kernel

end Erdos23Certificate87To88
