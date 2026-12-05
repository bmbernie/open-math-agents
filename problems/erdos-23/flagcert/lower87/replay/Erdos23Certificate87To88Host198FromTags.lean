import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost198
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x33) = (-220748439077577006779520000) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x33 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[198]?.getD #[]) = true := by decide +kernel

theorem checked198 : computedScore 0x33 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-220748439077577006779520000) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B198 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B198 Erdos23Certificate87To88Core.tags198 Erdos23Certificate87To88Core.tagsOK198 Erdos23Certificate87To88Core.labelsOK198, Erdos23Certificate87To88Core.taggedValue198]
  decide +kernel

end Erdos23Certificate87To88
