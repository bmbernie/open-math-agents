import Erdos23Certificate100H8SmallCorePackedSign4Row0Win000
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win032
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win064
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win096
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win128
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win160
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win192
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win224
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win256
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win288
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win320
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win352
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win384
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win416
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win448
import Erdos23Certificate100H8SmallCorePackedSign4Row0Win480

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem packSignReadOK4_0 (a : Fin 512) :
    indexedFlagValue 512 177 symmetryVector4_0 ranks4 a = packedSignRead4_0 a := by
  have bound : a.val < 512 := a.isLt
  by_cases in32 : a.val < 32
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 0 32 packSignWin4_0_0 (by omega) (by omega))
  by_cases in64 : a.val < 64
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 32 32 packSignWin4_0_32 (by omega) (by omega))
  by_cases in96 : a.val < 96
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 64 32 packSignWin4_0_64 (by omega) (by omega))
  by_cases in128 : a.val < 128
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 96 32 packSignWin4_0_96 (by omega) (by omega))
  by_cases in160 : a.val < 160
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 128 32 packSignWin4_0_128 (by omega) (by omega))
  by_cases in192 : a.val < 192
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 160 32 packSignWin4_0_160 (by omega) (by omega))
  by_cases in224 : a.val < 224
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 192 32 packSignWin4_0_192 (by omega) (by omega))
  by_cases in256 : a.val < 256
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 224 32 packSignWin4_0_224 (by omega) (by omega))
  by_cases in288 : a.val < 288
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 256 32 packSignWin4_0_256 (by omega) (by omega))
  by_cases in320 : a.val < 320
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 288 32 packSignWin4_0_288 (by omega) (by omega))
  by_cases in352 : a.val < 352
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 320 32 packSignWin4_0_320 (by omega) (by omega))
  by_cases in384 : a.val < 384
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 352 32 packSignWin4_0_352 (by omega) (by omega))
  by_cases in416 : a.val < 416
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 384 32 packSignWin4_0_384 (by omega) (by omega))
  by_cases in448 : a.val < 448
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 416 32 packSignWin4_0_416 (by omega) (by omega))
  by_cases in480 : a.val < 480
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 448 32 packSignWin4_0_448 (by omega) (by omega))
  exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_0 480 32 packSignWin4_0_480 (by omega) (by omega))

end Erdos23Certificate100H8SmallCore
