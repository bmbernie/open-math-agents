import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost230
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x8080473) = (0) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x8080473 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[230]?.getD #[]) = true := by decide +kernel

theorem checked230 : computedScore 0x8080473 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (0) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B230 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B230 Erdos23Certificate87To88Core.tags230 Erdos23Certificate87To88Core.tagsOK230 Erdos23Certificate87To88Core.labelsOK230, Erdos23Certificate87To88Core.taggedValue230]
  decide +kernel

end Erdos23Certificate87To88
