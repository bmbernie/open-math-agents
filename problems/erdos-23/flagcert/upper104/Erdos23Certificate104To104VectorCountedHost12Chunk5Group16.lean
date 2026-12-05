import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem host12group16 : scoreOne 0x80861 16 = -277950748233419112958014585600 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedOne_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
