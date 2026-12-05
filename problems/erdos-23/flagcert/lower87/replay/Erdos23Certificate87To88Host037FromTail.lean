import Erdos23Certificate87To88CoreHost037FastTail
import Erdos23Certificate87To88TailBridge
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxRecDepth 16500
set_option maxHeartbeats 0

private theorem compressed : compressedEmptyRootScore (packedMatrix 8 0x1044b) = (-151318257505689152548224000) := by
  decide +kernel

private theorem deletions : checkDeletionWords (h := 7) 0x1044b FlagHosts7.masks7
    (FlagHosts8.deletionWitnesses[37]?.getD #[]) = true := by decide +kernel

theorem checked37 : computedScore 0x1044b < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, compressed]
  change (-151318257505689152548224000) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.V37 + _ < 0
  rw [Erdos23Certificate87To88Core.tailValue37]
  decide +kernel

end Erdos23Certificate87To88
