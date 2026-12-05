import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK88 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x1005b3 0x820860c64ca6 = true := by
  decide +kernel

theorem checked88_0 : scoreChunk 0x1005b3 0 = -769896100689408000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem checked88_1 : scoreChunk 0x1005b3 1 = 213037665871726080000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem checked88_2 : scoreChunk 0x1005b3 2 = 663830234247140998834849113600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem checked88_3 : scoreChunk 0x1005b3 3 = -401391487005336989723090390400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem checked88_4 : scoreChunk 0x1005b3 4 = -617803437242597760000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem checked88_5 : scoreChunk 0x1005b3 5 = -50601172969521528058324435200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem checked88_6 : scoreChunk 0x1005b3 6 = 193687331949435918522333081600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem checked88 : computedScore 0x1005b3 < 0 := by
  rw [← sumChunks, checked88_0, checked88_1, checked88_2, checked88_3, checked88_4, checked88_5, checked88_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
