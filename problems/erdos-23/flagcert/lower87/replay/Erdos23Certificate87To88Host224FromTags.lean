import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost224
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x1040473) = (-114407163860186257114982400) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x1040473 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[224]?.getD #[]) = true := by decide +kernel

theorem checked224 : computedScore 0x1040473 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-114407163860186257114982400) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B224 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B224 Erdos23Certificate87To88Core.tags224 Erdos23Certificate87To88Core.tagsOK224 Erdos23Certificate87To88Core.labelsOK224, Erdos23Certificate87To88Core.taggedValue224]
  decide +kernel

end Erdos23Certificate87To88
