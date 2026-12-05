import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost210
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x73) = (-111617605831650368735347200) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x73 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[210]?.getD #[]) = true := by decide +kernel

theorem checked210 : computedScore 0x73 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-111617605831650368735347200) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B210 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B210 Erdos23Certificate87To88Core.tags210 Erdos23Certificate87To88Core.tagsOK210 Erdos23Certificate87To88Core.labelsOK210, Erdos23Certificate87To88Core.taggedValue210]
  decide +kernel

end Erdos23Certificate87To88
