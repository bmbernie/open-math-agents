import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked6_6 : scoreChunk 0x461 6 = 25427430770781396600958176000 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
