import Erdos23SingleEdgeRankAction1Part000
import Erdos23SingleEdgeRankAction1Part128
import Erdos23SingleEdgeRankAction1Part256
import Erdos23SingleEdgeRankAction1Part384

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core Erdos23Enumeration

theorem rankMapChecked1 : checkRelabeledRanks 512 110 sharedRanks transformedAuto1 transformedRank1 = true := by
  apply checkedRelabeling
  intro a upper
  by_cases at32 : a < 32
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      0 32 checked1_0 (by omega) (by omega)
  by_cases at64 : a < 64
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      32 32 checked1_32 (by omega) (by omega)
  by_cases at96 : a < 96
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      64 32 checked1_64 (by omega) (by omega)
  by_cases at128 : a < 128
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      96 32 checked1_96 (by omega) (by omega)
  by_cases at160 : a < 160
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      128 32 checked1_128 (by omega) (by omega)
  by_cases at192 : a < 192
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      160 32 checked1_160 (by omega) (by omega)
  by_cases at224 : a < 224
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      192 32 checked1_192 (by omega) (by omega)
  by_cases at256 : a < 256
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      224 32 checked1_224 (by omega) (by omega)
  by_cases at288 : a < 288
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      256 32 checked1_256 (by omega) (by omega)
  by_cases at320 : a < 320
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      288 32 checked1_288 (by omega) (by omega)
  by_cases at352 : a < 352
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      320 32 checked1_320 (by omega) (by omega)
  by_cases at384 : a < 384
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      352 32 checked1_352 (by omega) (by omega)
  by_cases at416 : a < 416
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      384 32 checked1_384 (by omega) (by omega)
  by_cases at448 : a < 448
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      416 32 checked1_416 (by omega) (by omega)
  by_cases at480 : a < 480
  · exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
      448 32 checked1_448 (by omega) (by omega)
  exact checkIndexWindow_at (checkRankAt transformedAuto1 transformedRank1)
    480 32 checked1_480 (by omega) (by omega)

end Erdos23SingleEdgeRank
