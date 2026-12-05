import Erdos23Certificate100H8SmallCorePackedCompleteSign4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 19000


def cachedQuadOrder4_10 : List (List (Fin 4)) := [[2, 0, 3, 1], [0, 2, 3, 1]]

theorem cachedQuadOrder4_10_ok : cachedQuadOrder4_10.all cachedGramSign4 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
