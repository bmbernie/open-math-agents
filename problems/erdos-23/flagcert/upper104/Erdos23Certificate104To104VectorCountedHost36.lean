import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK36 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x82113 0x404444444486 = true := by
  decide +kernel

theorem checked36_0 : scoreChunk 0x82113 0 = 21720273005692800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem checked36_1 : scoreChunk 0x82113 1 = -636782136642112208769414993600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem checked36_2 : scoreChunk 0x82113 2 = -277183858452459658265664806400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem checked36_3 : scoreChunk 0x82113 3 = -26596069523990290289163844800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem checked36_4 : scoreChunk 0x82113 4 = -521046271936803981269777752800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem checked36_5 : scoreChunk 0x82113 5 = 948205573519593204879424838400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem checked36_6 : scoreChunk 0x82113 6 = 78949134694101888793800115200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82113 0x404444444486 _ paddedOK36]
  decide +kernel

theorem checked36 : computedScore 0x82113 < 0 := by
  rw [← sumChunks, checked36_0, checked36_1, checked36_2, checked36_3, checked36_4, checked36_5, checked36_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
