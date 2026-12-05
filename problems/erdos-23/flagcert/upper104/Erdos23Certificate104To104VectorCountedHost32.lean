import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK32 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x10408b 0x82822020488e = true := by
  decide +kernel

theorem checked32_0 : scoreChunk 0x10408b 0 = 41666618330080128000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem checked32_1 : scoreChunk 0x10408b 1 = -585264505604518234117386086400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem checked32_2 : scoreChunk 0x10408b 2 = -731964979269528016597990574400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem checked32_3 : scoreChunk 0x10408b 3 = 671496587113176439470616622400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem checked32_4 : scoreChunk 0x10408b 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem checked32_5 : scoreChunk 0x10408b 5 = 689546726498977965924526651200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem checked32_6 : scoreChunk 0x10408b 6 = -85491208524246049413051609600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem checked32 : computedScore 0x10408b < 0 := by
  rw [← sumChunks, checked32_0, checked32_1, checked32_2, checked32_3, checked32_4, checked32_5, checked32_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
