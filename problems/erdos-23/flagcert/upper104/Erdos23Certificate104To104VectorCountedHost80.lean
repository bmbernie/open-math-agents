import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK80 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x34873 0x189210d27496 = true := by
  decide +kernel

theorem checked80_0 : scoreChunk 0x34873 0 = 81941776362540864000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem checked80_1 : scoreChunk 0x34873 1 = 49720477006126080000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem checked80_2 : scoreChunk 0x34873 2 = 356950989043659666774339883200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem checked80_3 : scoreChunk 0x34873 3 = -356316254823147935280382756800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem checked80_4 : scoreChunk 0x34873 4 = -678372401678146560000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem checked80_5 : scoreChunk 0x34873 5 = 49758844741847652817786195200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem checked80_6 : scoreChunk 0x34873 6 = 496305806532518884167533836800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem checked80 : computedScore 0x34873 < 0 := by
  rw [← sumChunks, checked80_0, checked80_1, checked80_2, checked80_3, checked80_4, checked80_5, checked80_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
