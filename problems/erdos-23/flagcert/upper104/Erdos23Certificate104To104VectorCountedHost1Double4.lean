import Erdos23Certificate104To104VectorCountedParts
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked1_4 : scoreChunk 0x1 4 = 0 := by
  decide +kernel

theorem checked1_5 : scoreChunk 0x1 5 = 1665661795511064379944211296000 := by
  decide +kernel
end Erdos23Certificate104To104VectorCounted
