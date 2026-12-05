import Erdos23Certificate100H8SmallCorePackedCompleteSign4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 19000


def cachedQuadOrder4_2 : List (List (Fin 4)) := [[3, 1, 2, 0], [1, 3, 2, 0]]

theorem cachedQuadOrder4_2_ok : cachedQuadOrder4_2.all cachedGramSign4 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
