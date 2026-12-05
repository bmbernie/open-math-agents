import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK57 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x109b13 0x8630c24c54c6 = true := by
  decide +kernel

theorem checked57_0 : scoreChunk 0x109b13 0 = 231068629637334720000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b13 0x8630c24c54c6 _ paddedOK57]
  decide +kernel

theorem checked57_1 : scoreChunk 0x109b13 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b13 0x8630c24c54c6 _ paddedOK57]
  decide +kernel

theorem checked57_2 : scoreChunk 0x109b13 2 = -1518494047473158600041096099200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b13 0x8630c24c54c6 _ paddedOK57]
  decide +kernel

theorem checked57_3 : scoreChunk 0x109b13 3 = -593433268470681258531557923200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b13 0x8630c24c54c6 _ paddedOK57]
  decide +kernel

theorem checked57_4 : scoreChunk 0x109b13 4 = 807778620470384640000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b13 0x8630c24c54c6 _ paddedOK57]
  decide +kernel

theorem checked57_5 : scoreChunk 0x109b13 5 = 1162984983155755096046498342400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b13 0x8630c24c54c6 _ paddedOK57]
  decide +kernel

theorem checked57_6 : scoreChunk 0x109b13 6 = -89915682699567522451518480000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x109b13 0x8630c24c54c6 _ paddedOK57]
  decide +kernel

theorem checked57 : computedScore 0x109b13 < 0 := by
  rw [← sumChunks, checked57_0, checked57_1, checked57_2, checked57_3, checked57_4, checked57_5, checked57_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
