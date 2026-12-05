import Erdos23Certificate104To104VectorCountedParts
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked1_2 : scoreChunk 0x1 2 = 0 := by
  decide +kernel

theorem checked1_3 : scoreChunk 0x1 3 = 0 := by
  decide +kernel
end Erdos23Certificate104To104VectorCounted
