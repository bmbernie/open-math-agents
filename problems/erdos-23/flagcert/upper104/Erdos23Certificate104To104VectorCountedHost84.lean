import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK84 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x5b3 0x860c64ca6 = true := by
  decide +kernel

theorem checked84_0 : scoreChunk 0x5b3 0 = 27258076475784000000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem checked84_1 : scoreChunk 0x5b3 1 = 729627547366979133585990076800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem checked84_2 : scoreChunk 0x5b3 2 = 131291270309297602605658233600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem checked84_3 : scoreChunk 0x5b3 3 = -223512431879278080000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem checked84_4 : scoreChunk 0x5b3 4 = 533006887032829440000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem checked84_5 : scoreChunk 0x5b3 5 = -1949929712951169451287101500800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem checked84_6 : scoreChunk 0x5b3 6 = 752247609605354626628700528000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x5b3 0x860c64ca6 _ paddedOK84]
  decide +kernel

theorem checked84 : computedScore 0x5b3 < 0 := by
  rw [← sumChunks, checked84_0, checked84_1, checked84_2, checked84_3, checked84_4, checked84_5, checked84_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
