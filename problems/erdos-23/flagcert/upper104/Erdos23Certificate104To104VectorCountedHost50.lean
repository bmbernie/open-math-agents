import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK50 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x1b13 0x30c24c5486 = true := by
  decide +kernel

theorem checked50_0 : scoreChunk 0x1b13 0 = -343261885588332480000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem checked50_1 : scoreChunk 0x1b13 1 = -392060187303192368265816403200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem checked50_2 : scoreChunk 0x1b13 2 = 1378478054104550602174106150400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem checked50_3 : scoreChunk 0x1b13 3 = -151180023040865280000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem checked50_4 : scoreChunk 0x1b13 4 = -970296948344908800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem checked50_5 : scoreChunk 0x1b13 5 = 630961012198156478611958908800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem checked50_6 : scoreChunk 0x1b13 6 = -152650784475620666560069113600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem checked50 : computedScore 0x1b13 < 0 := by
  rw [← sumChunks, checked50_0, checked50_1, checked50_2, checked50_3, checked50_4, checked50_5, checked50_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
