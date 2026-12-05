import Erdos23Certificate100H8SmallCorePackedCompleteSign4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 19000


def cachedQuadOrder4_8 : List (List (Fin 4)) := [[3, 0, 2, 1], [0, 3, 2, 1]]

theorem cachedQuadOrder4_8_ok : cachedQuadOrder4_8.all cachedGramSign4 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
