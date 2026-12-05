import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK95 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x119b3 0x83060ce7c86 = true := by
  decide +kernel

theorem checked95_0 : scoreChunk 0x119b3 0 = -303231213915493248000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x119b3 0x83060ce7c86 _ paddedOK95]
  decide +kernel

theorem checked95_1 : scoreChunk 0x119b3 1 = -222643672500751484844405852000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x119b3 0x83060ce7c86 _ paddedOK95]
  decide +kernel

theorem checked95_2 : scoreChunk 0x119b3 2 = -185980238956355407566639436800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x119b3 0x83060ce7c86 _ paddedOK95]
  decide +kernel

theorem checked95_3 : scoreChunk 0x119b3 3 = 565300375605504000000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x119b3 0x83060ce7c86 _ paddedOK95]
  decide +kernel

theorem checked95_4 : scoreChunk 0x119b3 4 = 1647475832646927360000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x119b3 0x83060ce7c86 _ paddedOK95]
  decide +kernel

theorem checked95_5 : scoreChunk 0x119b3 5 = 843484877213154795105077606400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x119b3 0x83060ce7c86 _ paddedOK95]
  decide +kernel

theorem checked95_6 : scoreChunk 0x119b3 6 = -2344416715286324226400331001600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x119b3 0x83060ce7c86 _ paddedOK95]
  decide +kernel

theorem checked95 : computedScore 0x119b3 < 0 := by
  rw [← sumChunks, checked95_0, checked95_1, checked95_2, checked95_3, checked95_4, checked95_5, checked95_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
