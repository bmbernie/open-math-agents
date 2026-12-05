import Erdos23Certificate105To105Fused
namespace Erdos23Certificate105To105PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem checked37 : computedScore 0x182113 < 0 := by
  rw [← Erdos23Certificate105To105Fused.fusedScore_eq]
  decide +kernel
end Erdos23Certificate105To105PreparedCounted
