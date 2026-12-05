import Erdos23Certificate100H8SmallCorePackedCompleteSign4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 19000


def cachedQuadOrder4_12 : List (List (Fin 4)) := [[3, 1, 0, 2], [1, 3, 0, 2]]

theorem cachedQuadOrder4_12_ok : cachedQuadOrder4_12.all cachedGramSign4 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
