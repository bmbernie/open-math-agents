import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK100 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x825b3 0x404c64c64ca6 = true := by
  decide +kernel

theorem checked100_0 : scoreChunk 0x825b3 0 = -65238812407492416000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x825b3 0x404c64c64ca6 _ paddedOK100]
  decide +kernel

theorem checked100_1 : scoreChunk 0x825b3 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x825b3 0x404c64c64ca6 _ paddedOK100]
  decide +kernel

theorem checked100_2 : scoreChunk 0x825b3 2 = 2343700750266009492697116993600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x825b3 0x404c64c64ca6 _ paddedOK100]
  decide +kernel

theorem checked100_3 : scoreChunk 0x825b3 3 = -373346648132212769293265817600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x825b3 0x404c64c64ca6 _ paddedOK100]
  decide +kernel

theorem checked100_4 : scoreChunk 0x825b3 4 = -266503443516414720000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x825b3 0x404c64c64ca6 _ paddedOK100]
  decide +kernel

theorem checked100_5 : scoreChunk 0x825b3 5 = -634200606402050846028395078400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x825b3 0x404c64c64ca6 _ paddedOK100]
  decide +kernel

theorem checked100_6 : scoreChunk 0x825b3 6 = -1004422001899598259844417689600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x825b3 0x404c64c64ca6 _ paddedOK100]
  decide +kernel

theorem checked100 : computedScore 0x825b3 < 0 := by
  rw [← sumChunks, checked100_0, checked100_1, checked100_2, checked100_3, checked100_4, checked100_5, checked100_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
