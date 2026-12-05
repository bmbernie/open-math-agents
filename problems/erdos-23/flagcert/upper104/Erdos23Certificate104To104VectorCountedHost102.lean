import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK102 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x1825b3 0xc24c64c64ca6 = true := by
  decide +kernel

theorem checked102_0 : scoreChunk 0x1825b3 0 = 443084955877428480000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1825b3 0xc24c64c64ca6 _ paddedOK102]
  decide +kernel

theorem checked102_1 : scoreChunk 0x1825b3 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1825b3 0xc24c64c64ca6 _ paddedOK102]
  decide +kernel

theorem checked102_2 : scoreChunk 0x1825b3 2 = -116151327540864000000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1825b3 0xc24c64c64ca6 _ paddedOK102]
  decide +kernel

theorem checked102_3 : scoreChunk 0x1825b3 3 = -335631443127805440000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1825b3 0xc24c64c64ca6 _ paddedOK102]
  decide +kernel

theorem checked102_4 : scoreChunk 0x1825b3 4 = 1740064109119015680000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1825b3 0xc24c64c64ca6 _ paddedOK102]
  decide +kernel

theorem checked102_5 : scoreChunk 0x1825b3 5 = 216896843434565484183429004800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1825b3 0xc24c64c64ca6 _ paddedOK102]
  decide +kernel

theorem checked102_6 : scoreChunk 0x1825b3 6 = -1948273898139172166331698899200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1825b3 0xc24c64c64ca6 _ paddedOK102]
  decide +kernel

theorem checked102 : computedScore 0x1825b3 < 0 := by
  rw [← sumChunks, checked102_0, checked102_1, checked102_2, checked102_3, checked102_4, checked102_5, checked102_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
