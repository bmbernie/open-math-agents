import Erdos23Certificate87To88TaggedTailBridge
import Erdos23Certificate87To88CoreTaggedHost223
import Erdos23Certificate87To88Split
import Erdos23Certificate87To88SmallChecked

namespace Erdos23Certificate87To88
open Erdos23Enumeration

set_option maxHeartbeats 0
set_option maxRecDepth 15000

private theorem emptyScore : compressedEmptyRootScore (packedMatrix 8 0x40473) = (-114601426705103905719878400) := by
  decide +kernel

private theorem deletions :
    checkDeletionWords (h := 7) 0x40473 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[223]?.getD #[]) = true := by decide +kernel

theorem checked223 : computedScore 0x40473 < 0 := by
  rw [split_estimate _ _ deletions Small.smallValuesCorrect, largeScore_eq_compressed,
    compressedLargeScore_eq_tail, emptyScore]
  change (-114601426705103905719878400) + Erdos23Certificate87To88Core.tail Erdos23Certificate87To88Core.B223 + _ < 0
  rw [← taggedTail_eq Erdos23Certificate87To88Core.B223 Erdos23Certificate87To88Core.tags223 Erdos23Certificate87To88Core.tagsOK223 Erdos23Certificate87To88Core.labelsOK223, Erdos23Certificate87To88Core.taggedValue223]
  decide +kernel

end Erdos23Certificate87To88
