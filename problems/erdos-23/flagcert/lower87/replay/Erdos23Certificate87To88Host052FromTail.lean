import Erdos23Certificate87To88CoreHost052FastTail
import Erdos23Certificate87To88TailBridge
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxRecDepth 16500
set_option maxHeartbeats 0

private theorem compressed : compressedEmptyRootScore (packedMatrix 8 0x8b) = (-151863776566609785662707200) := by
  decide +kernel

private theorem deletions : checkDeletionWords (h := 7) 0x8b FlagHosts7.masks7
    (FlagHosts8.deletionWitnesses[52]?.getD #[]) = true := by decide +kernel

theorem checked52 : computedScore 0x8b < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, compressed]
  change (-151863776566609785662707200) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.V52 + _ < 0
  rw [Erdos23Certificate87To88Core.tailValue52]
  decide +kernel

end Erdos23Certificate87To88
