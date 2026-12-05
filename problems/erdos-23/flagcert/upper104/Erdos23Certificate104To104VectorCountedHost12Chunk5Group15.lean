import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem host12group15 : scoreOne 0x80861 15 = -188300193675666521318228620800 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedOne_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
