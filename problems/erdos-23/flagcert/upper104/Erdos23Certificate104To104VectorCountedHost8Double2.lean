import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked8_2 : scoreChunk 0x10461 2 = 97509613601605104719408080800 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  decide +kernel

theorem checked8_3 : scoreChunk 0x10461 3 = 615913861053173760000000000000 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
