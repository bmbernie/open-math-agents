import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK77 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x4873 0x9210c25496 = true := by
  decide +kernel

theorem checked77_0 : scoreChunk 0x4873 0 = -80338514545529856000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem checked77_1 : scoreChunk 0x4873 1 = -95419760979684025117830643200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem checked77_2 : scoreChunk 0x4873 2 = -642250007975050455377073600000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem checked77_3 : scoreChunk 0x4873 3 = 26454304000587817035817027200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem checked77_4 : scoreChunk 0x4873 4 = 310625855171140189588519550400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem checked77_5 : scoreChunk 0x4873 5 = 565140468519828342407471990400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem checked77_6 : scoreChunk 0x4873 6 = -84223113009644426414796460800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x4873 0x9210c25496 _ paddedOK77]
  decide +kernel

theorem checked77 : computedScore 0x4873 < 0 := by
  rw [← sumChunks, checked77_0, checked77_1, checked77_2, checked77_3, checked77_4, checked77_5, checked77_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
