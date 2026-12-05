import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem checked3 : computedScore 0x4021 < 0 := by
  rw [← Erdos23Certificate104To104Indexed.indexedScore_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
