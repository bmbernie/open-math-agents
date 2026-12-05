import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost336
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x319b3) = (-112010708040299441432985600) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x319b3 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[336]?.getD #[]) = true := by decide +kernel

theorem checked336 : computedScore 0x319b3 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-112010708040299441432985600) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B336 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B336 Erdos23Certificate87To88Core.tags336 Erdos23Certificate87To88Core.tagsOK336 Erdos23Certificate87To88Core.labelsOK336, Erdos23Certificate87To88Core.taggedValue336]
  decide +kernel

end Erdos23Certificate87To88
