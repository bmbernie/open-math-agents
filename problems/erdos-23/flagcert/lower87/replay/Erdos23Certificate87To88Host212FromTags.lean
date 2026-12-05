import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost212
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x8473) = (-111199820822440446067603200) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x8473 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[212]?.getD #[]) = true := by decide +kernel

theorem checked212 : computedScore 0x8473 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-111199820822440446067603200) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B212 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B212 Erdos23Certificate87To88Core.tags212 Erdos23Certificate87To88Core.tagsOK212 Erdos23Certificate87To88Core.labelsOK212, Erdos23Certificate87To88Core.taggedValue212]
  decide +kernel

end Erdos23Certificate87To88
