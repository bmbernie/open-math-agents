import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK45 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x8713 0x408c24444e6 = true := by
  decide +kernel

theorem checked45_0 : scoreChunk 0x8713 0 = -86170091846021568000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem checked45_1 : scoreChunk 0x8713 1 = -228486304226280991248629409600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem checked45_2 : scoreChunk 0x8713 2 = -93136300467563157766351790400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem checked45_3 : scoreChunk 0x8713 3 = 1081685445009308198833266662400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem checked45_4 : scoreChunk 0x8713 4 = -485148474172454400000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem checked45_5 : scoreChunk 0x8713 5 = -88158588851824112721927273600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem checked45_6 : scoreChunk 0x8713 6 = -100596437394526865361721536000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem checked45 : computedScore 0x8713 < 0 := by
  rw [← sumChunks, checked45_0, checked45_1, checked45_2, checked45_3, checked45_4, checked45_5, checked45_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
