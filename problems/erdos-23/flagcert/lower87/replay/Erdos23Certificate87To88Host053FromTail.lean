import Erdos23Certificate87To88CoreHost053FastTail
import Erdos23Certificate87To88TailBridge
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxRecDepth 16500
set_option maxHeartbeats 0

private theorem compressed : compressedEmptyRootScore (packedMatrix 8 0x88b) = (639745931973595496610240000) := by
  decide +kernel

private theorem deletions : checkDeletionWords (h := 7) 0x88b FlagHosts7.masks7
    (FlagHosts8.deletionWitnesses[53]?.getD #[]) = true := by decide +kernel

theorem checked53 : computedScore 0x88b < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, compressed]
  change (639745931973595496610240000) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.V53 + _ < 0
  rw [Erdos23Certificate87To88Core.tailValue53]
  decide +kernel

end Erdos23Certificate87To88
