import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK78 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0xc873 0x49210c254d6 = true := by
  decide +kernel

theorem checked78_0 : scoreChunk 0xc873 0 = 43043521504427136000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem checked78_1 : scoreChunk 0xc873 1 = 80844027267767880515847940800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem checked78_2 : scoreChunk 0xc873 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem checked78_3 : scoreChunk 0xc873 3 = -538595739042395095680295168800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem checked78_4 : scoreChunk 0xc873 4 = 319948005381742118282021920800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem checked78_5 : scoreChunk 0xc873 5 = 64392264877490949574507516800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem checked78_6 : scoreChunk 0xc873 6 = 30357163706550197487905088000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xc873 0x49210c254d6 _ paddedOK78]
  decide +kernel

theorem checked78 : computedScore 0xc873 < 0 := by
  rw [← sumChunks, checked78_0, checked78_1, checked78_2, checked78_3, checked78_4, checked78_5, checked78_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
