import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part00
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part02
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part04
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part06
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part08
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part10
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part12
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part14
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part16
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part18
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part20
import Erdos23Certificate100H8SmallCorePackedCompleteSign4Part22

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

theorem quadSym4 : checkGramSymmetry 512 177 vectors4 ranks4 autos4 = true := by
  rw [gramSign4_eq]
  have split : autos4 = cachedQuadOrder4_0 ++ cachedQuadOrder4_2 ++ cachedQuadOrder4_4 ++ cachedQuadOrder4_6 ++ cachedQuadOrder4_8 ++ cachedQuadOrder4_10 ++ cachedQuadOrder4_12 ++ cachedQuadOrder4_14 ++ cachedQuadOrder4_16 ++ cachedQuadOrder4_18 ++ cachedQuadOrder4_20 ++ cachedQuadOrder4_22 := rfl
  rw [split]
  simp only [List.all_append, cachedQuadOrder4_0_ok, cachedQuadOrder4_2_ok, cachedQuadOrder4_4_ok, cachedQuadOrder4_6_ok, cachedQuadOrder4_8_ok, cachedQuadOrder4_10_ok, cachedQuadOrder4_12_ok, cachedQuadOrder4_14_ok, cachedQuadOrder4_16_ok, cachedQuadOrder4_18_ok, cachedQuadOrder4_20_ok, cachedQuadOrder4_22_ok, Bool.and_self]

end Erdos23Certificate100H8SmallCore
