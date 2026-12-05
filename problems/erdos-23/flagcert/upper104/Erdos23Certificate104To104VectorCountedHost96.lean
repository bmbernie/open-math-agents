import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK96 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x319b3 0x183060de7c86 = true := by
  decide +kernel

theorem checked96_0 : scoreChunk 0x319b3 0 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x319b3 0x183060de7c86 _ paddedOK96]
  decide +kernel

theorem checked96_1 : scoreChunk 0x319b3 1 = -61717921939138433078259072000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x319b3 0x183060de7c86 _ paddedOK96]
  decide +kernel

theorem checked96_2 : scoreChunk 0x319b3 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x319b3 0x183060de7c86 _ paddedOK96]
  decide +kernel

theorem checked96_3 : scoreChunk 0x319b3 3 = 1319034209746176000000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x319b3 0x183060de7c86 _ paddedOK96]
  decide +kernel

theorem checked96_4 : scoreChunk 0x319b3 4 = 3512999937261830400000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x319b3 0x183060de7c86 _ paddedOK96]
  decide +kernel

theorem checked96_5 : scoreChunk 0x319b3 5 = 739397862939385399595896512000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x319b3 0x183060de7c86 _ paddedOK96]
  decide +kernel

theorem checked96_6 : scoreChunk 0x319b3 6 = -5509724810325019397277927840000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x319b3 0x183060de7c86 _ paddedOK96]
  decide +kernel

theorem checked96 : computedScore 0x319b3 < 0 := by
  rw [← sumChunks, checked96_0, checked96_1, checked96_2, checked96_3, checked96_4, checked96_5, checked96_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
