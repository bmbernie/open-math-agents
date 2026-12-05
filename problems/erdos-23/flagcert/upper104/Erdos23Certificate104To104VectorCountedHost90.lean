import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK90 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x109b3 0x81060c67c86 = true := by
  decide +kernel

theorem checked90_0 : scoreChunk 0x109b3 0 = -303800075786946816000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem checked90_1 : scoreChunk 0x109b3 1 = -87011646920137715577614920800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem checked90_2 : scoreChunk 0x109b3 2 = -80727036556357454694878462400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem checked90_3 : scoreChunk 0x109b3 3 = -101552461383985920000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem checked90_4 : scoreChunk 0x109b3 4 = 472437922597280640000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem checked90_5 : scoreChunk 0x109b3 5 = 41609429635948671446482579200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem checked90_6 : scoreChunk 0x109b3 6 = 59033103291117032894849894400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem checked90 : computedScore 0x109b3 < 0 := by
  rw [← sumChunks, checked90_0, checked90_1, checked90_2, checked90_3, checked90_4, checked90_5, checked90_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
