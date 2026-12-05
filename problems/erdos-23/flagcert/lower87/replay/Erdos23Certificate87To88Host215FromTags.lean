import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost215
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x1008473) = (-112507054722347326606483200) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x1008473 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[215]?.getD #[]) = true := by decide +kernel

theorem checked215 : computedScore 0x1008473 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-112507054722347326606483200) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B215 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B215 Erdos23Certificate87To88Core.tags215 Erdos23Certificate87To88Core.tagsOK215 Erdos23Certificate87To88Core.labelsOK215, Erdos23Certificate87To88Core.taggedValue215]
  decide +kernel

end Erdos23Certificate87To88
