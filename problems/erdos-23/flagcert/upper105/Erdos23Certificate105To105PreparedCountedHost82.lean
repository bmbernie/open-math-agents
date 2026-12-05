import Erdos23Certificate105To105Indexed
namespace Erdos23Certificate105To105PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem checked82 : computedScore 0x1b3 < 0 := by
  rw [← Erdos23Certificate105To105Indexed.indexedScore_eq]
  decide +kernel
end Erdos23Certificate105To105PreparedCounted
