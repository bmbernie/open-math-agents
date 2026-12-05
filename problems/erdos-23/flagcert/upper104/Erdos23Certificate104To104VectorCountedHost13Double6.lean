import Erdos23Certificate104To104PaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK13 : Erdos23Certificate104To104PaddedReplay.valid 0x1061 0x20108a0092 = true := by
  decide +kernel

theorem checked13_6 : scoreChunk 0x1061 6 = 89303469866956528275836620800 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x1061 0x20108a0092 _ paddedOK13]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
