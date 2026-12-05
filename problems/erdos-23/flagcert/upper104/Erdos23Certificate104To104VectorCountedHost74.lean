import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK74 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x4073 0x8210c24496 = true := by
  decide +kernel

theorem checked74_0 : scoreChunk 0x4073 0 = 71518979648882304000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem checked74_1 : scoreChunk 0x4073 1 = -153184748139648543511249610400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem checked74_2 : scoreChunk 0x4073 2 = 393150886678761082112962274400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem checked74_3 : scoreChunk 0x4073 3 = -56714128762948450814010513600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem checked74_4 : scoreChunk 0x4073 4 = -150034519269085972969238868000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem checked74_5 : scoreChunk 0x4073 5 = -358632135158849583336592056000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem checked74_6 : scoreChunk 0x4073 6 = 253884911627193673649781974400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4073 0x8210c24496 _ paddedOK74]
  decide +kernel

theorem checked74 : computedScore 0x4073 < 0 := by
  rw [← sumChunks, checked74_0, checked74_1, checked74_2, checked74_3, checked74_4, checked74_5, checked74_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
