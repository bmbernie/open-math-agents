import Erdos23Certificate87To88CoreHost095FastTail
import Erdos23Certificate87To88TailBridge
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxRecDepth 16500
set_option maxHeartbeats 0

private theorem compressed : compressedEmptyRootScore (packedMatrix 8 0xc36113) = (0) := by
  decide +kernel

private theorem deletions : checkDeletionWords (h := 7) 0xc36113 FlagHosts7.masks7
    (FlagHosts8.deletionWitnesses[95]?.getD #[]) = true := by decide +kernel

theorem checked95 : computedScore 0xc36113 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, compressed]
  change (0) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.V95 + _ < 0
  rw [Erdos23Certificate87To88Core.tailValue95]
  decide +kernel

end Erdos23Certificate87To88
