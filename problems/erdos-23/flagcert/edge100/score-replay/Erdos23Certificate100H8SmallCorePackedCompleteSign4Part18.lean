import Erdos23Certificate100H8SmallCorePackedCompleteSign4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 19000


def cachedQuadOrder4_18 : List (List (Fin 4)) := [[2, 1, 0, 3], [1, 2, 0, 3]]

theorem cachedQuadOrder4_18_ok : cachedQuadOrder4_18.all cachedGramSign4 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
