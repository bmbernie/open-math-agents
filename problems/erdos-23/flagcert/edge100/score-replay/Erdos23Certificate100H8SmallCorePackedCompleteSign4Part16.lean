import Erdos23Certificate100H8SmallCorePackedCompleteSign4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 19000


def cachedQuadOrder4_16 : List (List (Fin 4)) := [[1, 0, 3, 2], [0, 1, 3, 2]]

theorem cachedQuadOrder4_16_ok : cachedQuadOrder4_16.all cachedGramSign4 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
