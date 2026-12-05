import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK40 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x36113 0x18c244546486 = true := by
  decide +kernel

theorem checked40_0 : scoreChunk 0x36113 0 = 205053188059222272000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem checked40_1 : scoreChunk 0x36113 1 = -264887654336363520000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem checked40_2 : scoreChunk 0x36113 2 = -14940170538249565093721544000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem checked40_3 : scoreChunk 0x36113 3 = -131020510806975417607017561600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem checked40_4 : scoreChunk 0x36113 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem checked40_5 : scoreChunk 0x36113 5 = 593406056335559480023790102400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem checked40_6 : scoreChunk 0x36113 6 = -387621666742106510299377792000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem checked40 : computedScore 0x36113 < 0 := by
  rw [← sumChunks, checked40_0, checked40_1, checked40_2, checked40_3, checked40_4, checked40_5, checked40_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
