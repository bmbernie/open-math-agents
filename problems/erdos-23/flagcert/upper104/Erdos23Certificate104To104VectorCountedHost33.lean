import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK33 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x13 0x404486 = true := by
  decide +kernel

theorem checked33_0 : scoreChunk 0x13 0 = 61548514791914304000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem checked33_1 : scoreChunk 0x13 1 = -552026839536116022079910462400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem checked33_2 : scoreChunk 0x13 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem checked33_3 : scoreChunk 0x13 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem checked33_4 : scoreChunk 0x13 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem checked33_5 : scoreChunk 0x13 5 = 186958066994438380719542956800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem checked33_6 : scoreChunk 0x13 6 = 303509504077670272795290662400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem checked33 : computedScore 0x13 < 0 := by
  rw [← sumChunks, checked33_0, checked33_1, checked33_2, checked33_3, checked33_4, checked33_5, checked33_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
