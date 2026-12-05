import Erdos23Certificate105To105Indexed
namespace Erdos23Certificate105To105PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem checked32 : computedScore 0x10408b < 0 := by
  rw [← Erdos23Certificate105To105Indexed.indexedScore_eq]
  decide +kernel
end Erdos23Certificate105To105PreparedCounted
