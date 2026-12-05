import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK91 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x209b3 0x101060d65c86 = true := by
  decide +kernel

theorem checked91_0 : scoreChunk 0x209b3 0 = -369039319388885376000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem checked91_1 : scoreChunk 0x209b3 1 = 221972869870577548524271008000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem checked91_2 : scoreChunk 0x209b3 2 = -191233344719778394330123041600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem checked91_3 : scoreChunk 0x209b3 3 = 283267079894985332382681984000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem checked91_4 : scoreChunk 0x209b3 4 = 472437922597280640000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem checked91_5 : scoreChunk 0x209b3 5 = -1269726241740276076185239395200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem checked91_6 : scoreChunk 0x209b3 6 = 852310268016586832293931059200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem checked91 : computedScore 0x209b3 < 0 := by
  rw [← sumChunks, checked91_0, checked91_1, checked91_2, checked91_3, checked91_4, checked91_5, checked91_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
