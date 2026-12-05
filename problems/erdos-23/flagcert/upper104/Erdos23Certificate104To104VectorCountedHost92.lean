import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK92 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x1009b3 0x821060c65c86 = true := by
  decide +kernel

theorem checked92_0 : scoreChunk 0x1009b3 0 = 33143154406217856000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1009b3 0x821060c65c86 _ paddedOK92]
  decide +kernel

theorem checked92_1 : scoreChunk 0x1009b3 1 = -77599396451376655199023680000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1009b3 0x821060c65c86 _ paddedOK92]
  decide +kernel

theorem checked92_2 : scoreChunk 0x1009b3 2 = 480676226343615310340832746400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1009b3 0x821060c65c86 _ paddedOK92]
  decide +kernel

theorem checked92_3 : scoreChunk 0x1009b3 3 = -164205272175611876455542912000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1009b3 0x821060c65c86 _ paddedOK92]
  decide +kernel

theorem checked92_4 : scoreChunk 0x1009b3 4 = -617803437242597760000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1009b3 0x821060c65c86 _ paddedOK92]
  decide +kernel

theorem checked92_5 : scoreChunk 0x1009b3 5 = 585809087378851744063619040000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1009b3 0x821060c65c86 _ paddedOK92]
  decide +kernel

theorem checked92_6 : scoreChunk 0x1009b3 6 = -240031124203334748141413001600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1009b3 0x821060c65c86 _ paddedOK92]
  decide +kernel

theorem checked92 : computedScore 0x1009b3 < 0 := by
  rw [← sumChunks, checked92_0, checked92_1, checked92_2, checked92_3, checked92_4, checked92_5, checked92_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
