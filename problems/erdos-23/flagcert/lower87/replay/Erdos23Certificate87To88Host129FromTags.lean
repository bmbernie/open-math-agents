import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost129
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x4040713) = (0) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x4040713 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[129]?.getD #[]) = true := by decide +kernel

theorem checked129 : computedScore 0x4040713 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (0) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B129 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B129 Erdos23Certificate87To88Core.tags129 Erdos23Certificate87To88Core.tagsOK129 Erdos23Certificate87To88Core.labelsOK129, Erdos23Certificate87To88Core.taggedValue129]
  decide +kernel

end Erdos23Certificate87To88
