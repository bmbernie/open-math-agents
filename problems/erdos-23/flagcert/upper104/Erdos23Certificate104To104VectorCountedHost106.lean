import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem checked106 : computedScore 0xce5b3 < 0 := by
  rw [← Erdos23Certificate104To104Indexed.indexedScore_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
