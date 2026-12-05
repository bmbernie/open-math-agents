import Erdos23Certificate104To104Indexed
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked4_0 : scoreChunk 0xc021 0 = -126411160344505344000000000000 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  decide +kernel

theorem checked4_1 : scoreChunk 0xc021 1 = -921679446889798306752860294400 := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
