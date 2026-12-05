import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked8_0 : scoreChunk 0x10461 0 = 167990497529766912000000000000 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  decide +kernel

theorem checked8_1 : scoreChunk 0x10461 1 = -478702892315123810214536779200 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
