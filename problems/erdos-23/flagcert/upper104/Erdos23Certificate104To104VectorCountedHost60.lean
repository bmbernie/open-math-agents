import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK60 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0xc033 0x48200c244c6 = true := by
  decide +kernel

theorem checked60_0 : scoreChunk 0xc033 0 = 202726265472384192000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem checked60_1 : scoreChunk 0xc033 1 = -637853293081783128168041731200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem checked60_2 : scoreChunk 0xc033 2 = 344304726949778009256996184800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem checked60_3 : scoreChunk 0xc033 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem checked60_4 : scoreChunk 0xc033 4 = 754382893379309482423551292800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem checked60_5 : scoreChunk 0xc033 5 = -471868350958996977196564953600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem checked60_6 : scoreChunk 0xc033 6 = -191702991504122778298518345600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem checked60 : computedScore 0xc033 < 0 := by
  rw [← sumChunks, checked60_0, checked60_1, checked60_2, checked60_3, checked60_4, checked60_5, checked60_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
