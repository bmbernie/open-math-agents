import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK54 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x41b13 0x2030ca4c5486 = true := by
  decide +kernel

theorem checked54_0 : scoreChunk 0x41b13 0 = -153001569795117120000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x41b13 0x2030ca4c5486 _ paddedOK54]
  decide +kernel

theorem checked54_1 : scoreChunk 0x41b13 1 = -353148159780495338629122799200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x41b13 0x2030ca4c5486 _ paddedOK54]
  decide +kernel

theorem checked54_2 : scoreChunk 0x41b13 2 = 335340760619042406768693384000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x41b13 0x2030ca4c5486 _ paddedOK54]
  decide +kernel

theorem checked54_3 : scoreChunk 0x41b13 3 = 319625525904103870150854369600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x41b13 0x2030ca4c5486 _ paddedOK54]
  decide +kernel

theorem checked54_4 : scoreChunk 0x41b13 4 = -847474549820236800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x41b13 0x2030ca4c5486 _ paddedOK54]
  decide +kernel

theorem checked54_5 : scoreChunk 0x41b13 5 = 862125813667856040924840172800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x41b13 0x2030ca4c5486 _ paddedOK54]
  decide +kernel

theorem checked54_6 : scoreChunk 0x41b13 6 = -163478583427245858723338956800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x41b13 0x2030ca4c5486 _ paddedOK54]
  decide +kernel

theorem checked54 : computedScore 0x41b13 < 0 := by
  rw [← sumChunks, checked54_0, checked54_1, checked54_2, checked54_3, checked54_4, checked54_5, checked54_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
