import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK82 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x1b3 0x60c64c86 = true := by
  decide +kernel

theorem checked82_0 : scoreChunk 0x1b3 0 = 301226465502014976000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem checked82_1 : scoreChunk 0x1b3 1 = 748076053055559163728119712000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem checked82_2 : scoreChunk 0x1b3 2 = -962360304559712966328653232000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem checked82_3 : scoreChunk 0x1b3 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem checked82_4 : scoreChunk 0x1b3 4 = 593575851468378240000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem checked82_5 : scoreChunk 0x1b3 5 = -840652500281914791816326150400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem checked82_6 : scoreChunk 0x1b3 6 = 160123679284298043827554272000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1b3 0x60c64c86 _ paddedOK82]
  decide +kernel

theorem checked82 : computedScore 0x1b3 < 0 := by
  rw [← sumChunks, checked82_0, checked82_1, checked82_2, checked82_3, checked82_4, checked82_5, checked82_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
