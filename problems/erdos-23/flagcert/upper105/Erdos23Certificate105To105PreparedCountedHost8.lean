import Erdos23Certificate105To105Fused
namespace Erdos23Certificate105To105PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem checked8 : computedScore 0x10461 < 0 := by
  rw [← Erdos23Certificate105To105Fused.fusedScore_eq]
  decide +kernel
end Erdos23Certificate105To105PreparedCounted
