import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK39 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0xe113 0x4c2444444c6 = true := by
  decide +kernel

theorem checked39_0 : scoreChunk 0xe113 0 = 124967918047541184000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem checked39_1 : scoreChunk 0xe113 1 = -548372235417211319484152059200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem checked39_2 : scoreChunk 0xe113 2 = -297654078041261512915077518400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem checked39_3 : scoreChunk 0xe113 3 = -158548474493503215603496106400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem checked39_4 : scoreChunk 0xe113 4 = -130780068609899481717978079200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem checked39_5 : scoreChunk 0xe113 5 = 1040919203203999571573693510400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem checked39_6 : scoreChunk 0xe113 6 = -30543024183976930725024710400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem checked39 : computedScore 0xe113 < 0 := by
  rw [← sumChunks, checked39_0, checked39_1, checked39_2, checked39_3, checked39_4, checked39_5, checked39_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
