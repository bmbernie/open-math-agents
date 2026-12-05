import Erdos23Certificate87To88CoreHost101FastTail
import Erdos23Certificate87To88TailBridge
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxRecDepth 16500
set_option maxHeartbeats 0

private theorem compressed : compressedEmptyRootScore (packedMatrix 8 0x4036113) = (0) := by
  decide +kernel

private theorem deletions : checkDeletionWords (h := 7) 0x4036113 FlagHosts7.masks7
    (FlagHosts8.deletionWitnesses[101]?.getD #[]) = true := by decide +kernel

theorem checked101 : computedScore 0x4036113 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, compressed]
  change (0) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.V101 + _ < 0
  rw [Erdos23Certificate87To88Core.tailValue101]
  decide +kernel

end Erdos23Certificate87To88
