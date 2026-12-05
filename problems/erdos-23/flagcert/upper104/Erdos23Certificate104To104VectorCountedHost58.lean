import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK58 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x33 0xc24486 = true := by
  decide +kernel

theorem checked58_0 : scoreChunk 0x33 0 = 426877054045263360000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem checked58_1 : scoreChunk 0x33 1 = -1729751973347792411642649024000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem checked58_2 : scoreChunk 0x33 2 = -469367693352835200000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem checked58_3 : scoreChunk 0x33 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem checked58_4 : scoreChunk 0x33 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem checked58_5 : scoreChunk 0x33 5 = 1802407304750129958628506528000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem checked58_6 : scoreChunk 0x33 6 = -30175462868510509127716723200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem checked58 : computedScore 0x33 < 0 := by
  rw [← sumChunks, checked58_0, checked58_1, checked58_2, checked58_3, checked58_4, checked58_5, checked58_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
