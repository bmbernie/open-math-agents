import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK97 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x499b3 0x243068ce5cc6 = true := by
  decide +kernel

theorem checked97_0 : scoreChunk 0x499b3 0 = 207769382474201856000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x499b3 0x243068ce5cc6 _ paddedOK97]
  decide +kernel

theorem checked97_1 : scoreChunk 0x499b3 1 = 364328608348615680000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x499b3 0x243068ce5cc6 _ paddedOK97]
  decide +kernel

theorem checked97_2 : scoreChunk 0x499b3 2 = -116151327540864000000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x499b3 0x243068ce5cc6 _ paddedOK97]
  decide +kernel

theorem checked97_3 : scoreChunk 0x499b3 3 = -309709233776194560000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x499b3 0x243068ce5cc6 _ paddedOK97]
  decide +kernel

theorem checked97_4 : scoreChunk 0x499b3 4 = -423982751048841600000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x499b3 0x243068ce5cc6 _ paddedOK97]
  decide +kernel

theorem checked97_5 : scoreChunk 0x499b3 5 = 270737916584242401639154656000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x499b3 0x243068ce5cc6 _ paddedOK97]
  decide +kernel

theorem checked97_6 : scoreChunk 0x499b3 6 = 6996642219750215222782099200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x499b3 0x243068ce5cc6 _ paddedOK97]
  decide +kernel

theorem checked97 : computedScore 0x499b3 < 0 := by
  rw [← sumChunks, checked97_0, checked97_1, checked97_2, checked97_3, checked97_4, checked97_5, checked97_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
