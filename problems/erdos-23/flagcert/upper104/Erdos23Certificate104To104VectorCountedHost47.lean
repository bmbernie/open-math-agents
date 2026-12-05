import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK47 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x40713 0x2008ca4444a6 = true := by
  decide +kernel

theorem checked47_0 : scoreChunk 0x40713 0 = -113986184987505600000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem checked47_1 : scoreChunk 0x40713 1 = -69958196091912429155764324800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem checked47_2 : scoreChunk 0x40713 2 = -481219621619441052094924161600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem checked47_3 : scoreChunk 0x40713 3 = 1231283949911220940985661364800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem checked47_4 : scoreChunk 0x40713 4 = -485148474172454400000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem checked47_5 : scoreChunk 0x40713 5 = 33658274584019358608373561600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem checked47_6 : scoreChunk 0x40713 6 = -114640506640320551267196758400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem checked47 : computedScore 0x40713 < 0 := by
  rw [← sumChunks, checked47_0, checked47_1, checked47_2, checked47_3, checked47_4, checked47_5, checked47_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
