import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked6_2 : scoreChunk 0x461 2 = -629246199038362123061322309600 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  decide +kernel

theorem checked6_3 : scoreChunk 0x461 3 = 0 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
