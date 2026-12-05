import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK52 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x11b13 0x830c24c7486 = true := by
  decide +kernel

theorem checked52_0 : scoreChunk 0x11b13 0 = -119088519288209856000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x11b13 0x830c24c7486 _ paddedOK52]
  decide +kernel

theorem checked52_1 : scoreChunk 0x11b13 1 = -432270136964561931696854793600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x11b13 0x830c24c7486 _ paddedOK52]
  decide +kernel

theorem checked52_2 : scoreChunk 0x11b13 2 = -30671621522700055157925957600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x11b13 0x830c24c7486 _ paddedOK52]
  decide +kernel

theorem checked52_3 : scoreChunk 0x11b13 3 = 1249253285034611540225244225600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x11b13 0x830c24c7486 _ paddedOK52]
  decide +kernel

theorem checked52_4 : scoreChunk 0x11b13 4 = -847474549820236800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x11b13 0x830c24c7486 _ paddedOK52]
  decide +kernel

theorem checked52_5 : scoreChunk 0x11b13 5 = -90406686427270247195741025600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x11b13 0x830c24c7486 _ paddedOK52]
  decide +kernel

theorem checked52_6 : scoreChunk 0x11b13 6 = 270647475863458979879745782400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x11b13 0x830c24c7486 _ paddedOK52]
  decide +kernel

theorem checked52 : computedScore 0x11b13 < 0 := by
  rw [← sumChunks, checked52_0, checked52_1, checked52_2, checked52_3, checked52_4, checked52_5, checked52_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
