import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost211
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x473) = (-114417880607866774319020800) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x473 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[211]?.getD #[]) = true := by decide +kernel

theorem checked211 : computedScore 0x473 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-114417880607866774319020800) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B211 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B211 Erdos23Certificate87To88Core.tags211 Erdos23Certificate87To88Core.tagsOK211 Erdos23Certificate87To88Core.labelsOK211, Erdos23Certificate87To88Core.taggedValue211]
  decide +kernel

end Erdos23Certificate87To88
