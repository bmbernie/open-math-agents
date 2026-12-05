import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK48 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x100713 0x8208c24444a6 = true := by
  decide +kernel

theorem checked48_0 : scoreChunk 0x100713 0 = 23640390972209088000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem checked48_1 : scoreChunk 0x100713 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem checked48_2 : scoreChunk 0x100713 2 = 141988484376886403610913204800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem checked48_3 : scoreChunk 0x100713 3 = 454528531487463872514425380800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem checked48_4 : scoreChunk 0x100713 4 = 486783609489603170959567399200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem checked48_5 : scoreChunk 0x100713 5 = -1542453222852390095831249080800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem checked48_6 : scoreChunk 0x100713 6 = 435501456899615500278416716800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem checked48 : computedScore 0x100713 < 0 := by
  rw [← sumChunks, checked48_0, checked48_1, checked48_2, checked48_3, checked48_4, checked48_5, checked48_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
