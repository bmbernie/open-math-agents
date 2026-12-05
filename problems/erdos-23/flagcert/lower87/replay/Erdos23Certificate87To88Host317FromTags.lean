import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost317
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x4109b3) = (-113653402926452762343897600) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x4109b3 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[317]?.getD #[]) = true := by decide +kernel

theorem checked317 : computedScore 0x4109b3 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-113653402926452762343897600) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B317 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B317 Erdos23Certificate87To88Core.tags317 Erdos23Certificate87To88Core.tagsOK317 Erdos23Certificate87To88Core.labelsOK317, Erdos23Certificate87To88Core.taggedValue317]
  decide +kernel

end Erdos23Certificate87To88
