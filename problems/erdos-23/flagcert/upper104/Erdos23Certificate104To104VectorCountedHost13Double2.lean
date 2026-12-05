import Erdos23Certificate104To104PaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK13 : Erdos23Certificate104To104PaddedReplay.valid 0x1061 0x20108a0092 = true := by
  decide +kernel

theorem checked13_2 : scoreChunk 0x1061 2 = -1270637851770197630164560931200 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x1061 0x20108a0092 _ paddedOK13]
  decide +kernel

theorem checked13_3 : scoreChunk 0x1061 3 = 0 := by
  rw [← Erdos23Certificate104To104PaddedReplay.scorePaddedChunk_eq 0x1061 0x20108a0092 _ paddedOK13]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
