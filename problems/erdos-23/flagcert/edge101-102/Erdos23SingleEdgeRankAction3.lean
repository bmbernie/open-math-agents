import Erdos23SingleEdgeRankAction3Part000
import Erdos23SingleEdgeRankAction3Part128
import Erdos23SingleEdgeRankAction3Part256
import Erdos23SingleEdgeRankAction3Part384

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erd23Core Erdos23Enumeration

theorem rankMapChecked3 : checkRelabeledRanks 512 110 sharedRanks transformedAuto3 transformedRank3 = true := by
  apply checkedRelabeling
  intro a upper
  by_cases at32 : a < 32
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      0 32 checked3_0 (by omega) (by omega)
  by_cases at64 : a < 64
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      32 32 checked3_32 (by omega) (by omega)
  by_cases at96 : a < 96
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      64 32 checked3_64 (by omega) (by omega)
  by_cases at128 : a < 128
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      96 32 checked3_96 (by omega) (by omega)
  by_cases at160 : a < 160
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      128 32 checked3_128 (by omega) (by omega)
  by_cases at192 : a < 192
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      160 32 checked3_160 (by omega) (by omega)
  by_cases at224 : a < 224
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      192 32 checked3_192 (by omega) (by omega)
  by_cases at256 : a < 256
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      224 32 checked3_224 (by omega) (by omega)
  by_cases at288 : a < 288
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      256 32 checked3_256 (by omega) (by omega)
  by_cases at320 : a < 320
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      288 32 checked3_288 (by omega) (by omega)
  by_cases at352 : a < 352
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      320 32 checked3_320 (by omega) (by omega)
  by_cases at384 : a < 384
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      352 32 checked3_352 (by omega) (by omega)
  by_cases at416 : a < 416
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      384 32 checked3_384 (by omega) (by omega)
  by_cases at448 : a < 448
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      416 32 checked3_416 (by omega) (by omega)
  by_cases at480 : a < 480
  · exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
      448 32 checked3_448 (by omega) (by omega)
  exact checkIndexWindow_at (checkRankAt transformedAuto3 transformedRank3)
    480 32 checked3_480 (by omega) (by omega)

end Erdos23SingleEdgeRank
