import Erdos23Certificate87To88CoreHost034FastTail
import Erdos23Certificate87To88TailBridge
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxRecDepth 16500
set_option maxHeartbeats 0

private theorem compressed : compressedEmptyRootScore (packedMatrix 8 0x844b) = (-930408774291192475004544000) := by
  decide +kernel

private theorem deletions : checkDeletionWords (h := 7) 0x844b FlagHosts7.masks7
    (FlagHosts8.deletionWitnesses[34]?.getD #[]) = true := by decide +kernel

theorem checked34 : computedScore 0x844b < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, compressed]
  change (-930408774291192475004544000) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.V34 + _ < 0
  rw [Erdos23Certificate87To88Core.tailValue34]
  decide +kernel

end Erdos23Certificate87To88
