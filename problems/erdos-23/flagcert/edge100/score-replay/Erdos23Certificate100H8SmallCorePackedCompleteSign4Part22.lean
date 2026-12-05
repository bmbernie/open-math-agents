import Erdos23Certificate100H8SmallCorePackedCompleteSign4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 19000


def cachedQuadOrder4_22 : List (List (Fin 4)) := [[1, 0, 2, 3], [0, 1, 2, 3]]

theorem cachedQuadOrder4_22_ok : cachedQuadOrder4_22.all cachedGramSign4 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
