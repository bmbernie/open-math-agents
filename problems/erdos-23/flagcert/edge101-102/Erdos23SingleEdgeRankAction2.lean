import Erdos23SingleEdgeRankAction2Part000
import Erdos23SingleEdgeRankAction2Part128
import Erdos23SingleEdgeRankAction2Part256
import Erdos23SingleEdgeRankAction2Part384

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core Erdos23Enumeration

theorem rankMapChecked2 : checkRelabeledRanks 512 110 sharedRanks transformedAuto2 transformedRank2 = true := by
  apply checkedRelabeling
  intro a upper
  by_cases at32 : a < 32
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      0 32 checked2_0 (by omega) (by omega)
  by_cases at64 : a < 64
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      32 32 checked2_32 (by omega) (by omega)
  by_cases at96 : a < 96
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      64 32 checked2_64 (by omega) (by omega)
  by_cases at128 : a < 128
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      96 32 checked2_96 (by omega) (by omega)
  by_cases at160 : a < 160
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      128 32 checked2_128 (by omega) (by omega)
  by_cases at192 : a < 192
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      160 32 checked2_160 (by omega) (by omega)
  by_cases at224 : a < 224
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      192 32 checked2_192 (by omega) (by omega)
  by_cases at256 : a < 256
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      224 32 checked2_224 (by omega) (by omega)
  by_cases at288 : a < 288
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      256 32 checked2_256 (by omega) (by omega)
  by_cases at320 : a < 320
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      288 32 checked2_288 (by omega) (by omega)
  by_cases at352 : a < 352
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      320 32 checked2_320 (by omega) (by omega)
  by_cases at384 : a < 384
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      352 32 checked2_352 (by omega) (by omega)
  by_cases at416 : a < 416
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      384 32 checked2_384 (by omega) (by omega)
  by_cases at448 : a < 448
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      416 32 checked2_416 (by omega) (by omega)
  by_cases at480 : a < 480
  · exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
      448 32 checked2_448 (by omega) (by omega)
  exact checkIndexWindow_at (checkRankAt transformedAuto2 transformedRank2)
    480 32 checked2_480 (by omega) (by omega)

end Erdos23SingleEdgeRank
