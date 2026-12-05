import Erdos23Certificate87To88CompressedLarge
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem largeCorrect : compressedLargeScore (packedMatrix 8 0x1) = (-67878975284247758596704000) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x1 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[1]?.getD #[]) = true := by
  decide +kernel

theorem checked1 : computedScore 0x1 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed, largeCorrect]
  decide +kernel

end Erdos23Certificate87To88
