import Erdos23Certificate100H8SmallCorePackedCompleteSign4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 19000


def cachedQuadOrder4_6 : List (List (Fin 4)) := [[3, 2, 0, 1], [2, 3, 0, 1]]

theorem cachedQuadOrder4_6_ok : cachedQuadOrder4_6.all cachedGramSign4 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
