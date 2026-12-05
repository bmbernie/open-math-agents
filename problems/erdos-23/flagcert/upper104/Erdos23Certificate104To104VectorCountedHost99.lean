import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK99 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0xa5b3 0x44864c64ce6 = true := by
  decide +kernel

theorem checked99_0 : scoreChunk 0xa5b3 0 = 18425621144456064000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa5b3 0x44864c64ce6 _ paddedOK99]
  decide +kernel

theorem checked99_1 : scoreChunk 0xa5b3 1 = 352117447005749781370877200800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa5b3 0x44864c64ce6 _ paddedOK99]
  decide +kernel

theorem checked99_2 : scoreChunk 0xa5b3 2 = -318062204909795566272769516800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa5b3 0x44864c64ce6 _ paddedOK99]
  decide +kernel

theorem checked99_3 : scoreChunk 0xa5b3 3 = -382724697565647360000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa5b3 0x44864c64ce6 _ paddedOK99]
  decide +kernel

theorem checked99_4 : scoreChunk 0xa5b3 4 = 823737916323463680000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa5b3 0x44864c64ce6 _ paddedOK99]
  decide +kernel

theorem checked99_5 : scoreChunk 0xa5b3 5 = -902079309953399198337724761600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa5b3 0x44864c64ce6 _ paddedOK99]
  decide +kernel

theorem checked99_6 : scoreChunk 0xa5b3 6 = 408574474236706598027974166400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa5b3 0x44864c64ce6 _ paddedOK99]
  decide +kernel

theorem checked99 : computedScore 0xa5b3 < 0 := by
  rw [← sumChunks, checked99_0, checked99_1, checked99_2, checked99_3, checked99_4, checked99_5, checked99_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
