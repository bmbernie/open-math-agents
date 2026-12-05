import Erdos23PinnedDegreeElevenData

namespace Erdos23PinnedDegreeEleven
set_option maxRecDepth 18000
set_option maxHeartbeats 0

theorem checked0 : score 0 < 0 := by decide +kernel

theorem checked1 : score 1 < 0 := by decide +kernel

theorem checked2 : score 3 < 0 := by decide +kernel

theorem checked3 : score 5 < 0 := by decide +kernel

theorem checked4 : score 11 < 0 := by decide +kernel

theorem checked5 : score 21 < 0 := by decide +kernel

end Erdos23PinnedDegreeEleven
