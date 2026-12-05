import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK103 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x65b3 0xca64c64ca6 = true := by
  decide +kernel

theorem checked103_0 : scoreChunk 0x65b3 0 = -572242998440437632000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x65b3 0xca64c64ca6 _ paddedOK103]
  decide +kernel

theorem checked103_1 : scoreChunk 0x65b3 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x65b3 0xca64c64ca6 _ paddedOK103]
  decide +kernel

theorem checked103_2 : scoreChunk 0x65b3 2 = -3218047501980341578111679808000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x65b3 0xca64c64ca6 _ paddedOK103]
  decide +kernel

theorem checked103_3 : scoreChunk 0x65b3 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x65b3 0xca64c64ca6 _ paddedOK103]
  decide +kernel

theorem checked103_4 : scoreChunk 0x65b3 4 = 2471213748970391040000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x65b3 0xca64c64ca6 _ paddedOK103]
  decide +kernel

theorem checked103_5 : scoreChunk 0x65b3 5 = 714068058479474090009834092800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x65b3 0xca64c64ca6 _ paddedOK103]
  decide +kernel

theorem checked103_6 : scoreChunk 0x65b3 6 = 604997943428973884986427616000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x65b3 0xca64c64ca6 _ paddedOK103]
  decide +kernel

theorem checked103 : computedScore 0x65b3 < 0 := by
  rw [← sumChunks, checked103_0, checked103_1, checked103_2, checked103_3, checked103_4, checked103_5, checked103_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
