import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK75 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x84073 0x408610c24496 = true := by
  decide +kernel

theorem checked75_0 : scoreChunk 0x84073 0 = -117399825523233792000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84073 0x408610c24496 _ paddedOK75]
  decide +kernel

theorem checked75_1 : scoreChunk 0x84073 1 = -202700342363904000000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84073 0x408610c24496 _ paddedOK75]
  decide +kernel

theorem checked75_2 : scoreChunk 0x84073 2 = -457928574702213091687173532800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84073 0x408610c24496 _ paddedOK75]
  decide +kernel

theorem checked75_3 : scoreChunk 0x84073 3 = -226666397516380829723090390400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84073 0x408610c24496 _ paddedOK75]
  decide +kernel

theorem checked75_4 : scoreChunk 0x84073 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84073 0x408610c24496 _ paddedOK75]
  decide +kernel

theorem checked75_5 : scoreChunk 0x84073 5 = 753613865550074964800133014400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84073 0x408610c24496 _ paddedOK75]
  decide +kernel

theorem checked75_6 : scoreChunk 0x84073 6 = 251070519386616816642124723200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x84073 0x408610c24496 _ paddedOK75]
  decide +kernel

theorem checked75 : computedScore 0x84073 < 0 := by
  rw [← sumChunks, checked75_0, checked75_1, checked75_2, checked75_3, checked75_4, checked75_5, checked75_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
