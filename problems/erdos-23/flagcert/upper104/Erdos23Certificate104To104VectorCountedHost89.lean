import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK89 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x9b3 0x1060c65c86 = true := by
  decide +kernel

theorem checked89_0 : scoreChunk 0x9b3 0 = -141160746515652864000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem checked89_1 : scoreChunk 0x9b3 1 = -495752363774750481488281130400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem checked89_2 : scoreChunk 0x9b3 2 = -653819601076785927400512772800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem checked89_3 : scoreChunk 0x9b3 3 = -65951710487308800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem checked89_4 : scoreChunk 0x9b3 4 = 533006887032829440000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem checked89_5 : scoreChunk 0x9b3 5 = 408080806904513191989446121600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem checked89_6 : scoreChunk 0x9b3 6 = 415585959535608191082938908800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem checked89 : computedScore 0x9b3 < 0 := by
  rw [← sumChunks, checked89_0, checked89_1, checked89_2, checked89_3, checked89_4, checked89_5, checked89_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
