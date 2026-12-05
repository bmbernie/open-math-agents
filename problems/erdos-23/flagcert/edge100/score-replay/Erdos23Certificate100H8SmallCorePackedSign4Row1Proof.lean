import Erdos23Certificate100H8SmallCorePackedSign4Row1Win000
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win032
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win064
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win096
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win128
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win160
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win192
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win224
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win256
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win288
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win320
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win352
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win384
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win416
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win448
import Erdos23Certificate100H8SmallCorePackedSign4Row1Win480

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem packSignReadOK4_1 (a : Fin 512) :
    indexedFlagValue 512 177 symmetryVector4_1 ranks4 a = packedSignRead4_1 a := by
  have bound : a.val < 512 := a.isLt
  by_cases in32 : a.val < 32
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 0 32 packSignWin4_1_0 (by omega) (by omega))
  by_cases in64 : a.val < 64
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 32 32 packSignWin4_1_32 (by omega) (by omega))
  by_cases in96 : a.val < 96
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 64 32 packSignWin4_1_64 (by omega) (by omega))
  by_cases in128 : a.val < 128
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 96 32 packSignWin4_1_96 (by omega) (by omega))
  by_cases in160 : a.val < 160
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 128 32 packSignWin4_1_128 (by omega) (by omega))
  by_cases in192 : a.val < 192
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 160 32 packSignWin4_1_160 (by omega) (by omega))
  by_cases in224 : a.val < 224
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 192 32 packSignWin4_1_192 (by omega) (by omega))
  by_cases in256 : a.val < 256
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 224 32 packSignWin4_1_224 (by omega) (by omega))
  by_cases in288 : a.val < 288
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 256 32 packSignWin4_1_256 (by omega) (by omega))
  by_cases in320 : a.val < 320
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 288 32 packSignWin4_1_288 (by omega) (by omega))
  by_cases in352 : a.val < 352
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 320 32 packSignWin4_1_320 (by omega) (by omega))
  by_cases in384 : a.val < 384
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 352 32 packSignWin4_1_352 (by omega) (by omega))
  by_cases in416 : a.val < 416
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 384 32 packSignWin4_1_384 (by omega) (by omega))
  by_cases in448 : a.val < 448
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 416 32 packSignWin4_1_416 (by omega) (by omega))
  by_cases in480 : a.val < 480
  · exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 448 32 packSignWin4_1_448 (by omega) (by omega))
  exact of_decide_eq_true (checkIndexWindow_at packSignCheck4_1 480 32 packSignWin4_1_480 (by omega) (by omega))

end Erdos23Certificate100H8SmallCore
