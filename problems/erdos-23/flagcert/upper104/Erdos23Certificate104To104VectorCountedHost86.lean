import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK86 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x105b3 0x80860c66ca6 = true := by
  decide +kernel

theorem checked86_0 : scoreChunk 0x105b3 0 = -11578771148003136000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem checked86_1 : scoreChunk 0x105b3 1 = -196923796581962559400074352800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem checked86_2 : scoreChunk 0x105b3 2 = -159099399830348520024606616800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem checked86_3 : scoreChunk 0x105b3 3 = -465922405468396800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem checked86_4 : scoreChunk 0x105b3 4 = 472437922597280640000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem checked86_5 : scoreChunk 0x105b3 5 = 166210093673818120110924801600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem checked86_6 : scoreChunk 0x105b3 6 = 194865585054108106601584598400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem checked86 : computedScore 0x105b3 < 0 := by
  rw [← sumChunks, checked86_0, checked86_1, checked86_2, checked86_3, checked86_4, checked86_5, checked86_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
