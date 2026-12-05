import Erdos23SingleEdgeRankData
import FlagReplayRankActionComposition
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

def composedActionOK := checkRankCompositionAt 110 transformedRank0 transformedRank1 transformedRank2

private theorem comp0 : checkIndexWindow composedActionOK 0 16 = true := by
  decide +kernel

private theorem comp16 : checkIndexWindow composedActionOK 16 16 = true := by
  decide +kernel

private theorem comp32 : checkIndexWindow composedActionOK 32 16 = true := by
  decide +kernel

private theorem comp48 : checkIndexWindow composedActionOK 48 16 = true := by
  decide +kernel

private theorem comp64 : checkIndexWindow composedActionOK 64 16 = true := by
  decide +kernel

private theorem comp80 : checkIndexWindow composedActionOK 80 16 = true := by
  decide +kernel

private theorem comp96 : checkIndexWindow composedActionOK 96 15 = true := by
  decide +kernel

theorem rankComposition (i : Nat) (hi : i < 111) : composedActionOK i = true := by
  by_cases lt16 : i < 16
  · exact checkIndexWindow_at composedActionOK 0 16 comp0 (by omega) (by omega)
  by_cases lt32 : i < 32
  · exact checkIndexWindow_at composedActionOK 16 16 comp16 (by omega) (by omega)
  by_cases lt48 : i < 48
  · exact checkIndexWindow_at composedActionOK 32 16 comp32 (by omega) (by omega)
  by_cases lt64 : i < 64
  · exact checkIndexWindow_at composedActionOK 48 16 comp48 (by omega) (by omega)
  by_cases lt80 : i < 80
  · exact checkIndexWindow_at composedActionOK 64 16 comp64 (by omega) (by omega)
  by_cases lt96 : i < 96
  · exact checkIndexWindow_at composedActionOK 80 16 comp80 (by omega) (by omega)
  exact checkIndexWindow_at composedActionOK 96 15 comp96 (by omega) (by omega)

theorem identityRank : transformedRank3 = Array.range 111 := by decide +kernel

end Erdos23SingleEdgeRank
