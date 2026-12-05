import Erdos23Certificate100H8SmallCorePackedCompleteSign4Data

namespace Erdos23Certificate100H8SmallCore
set_option maxHeartbeats 0
set_option maxRecDepth 19000


def cachedQuadOrder4_4 : List (List (Fin 4)) := [[2, 1, 3, 0], [1, 2, 3, 0]]

theorem cachedQuadOrder4_4_ok : cachedQuadOrder4_4.all cachedGramSign4 = true := by decide +kernel

end Erdos23Certificate100H8SmallCore
