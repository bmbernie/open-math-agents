import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK63 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x473 0x810c244b6 = true := by
  decide +kernel

theorem checked63_0 : scoreChunk 0x473 0 = -27711566308863360000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem checked63_1 : scoreChunk 0x473 1 = 71352501822900257276494900800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem checked63_2 : scoreChunk 0x473 2 = -196313217286234283833902796800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem checked63_3 : scoreChunk 0x473 3 = -303949839421831680000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem checked63_4 : scoreChunk 0x473 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem checked63_5 : scoreChunk 0x473 5 = 310660473393173473310068944000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem checked63_6 : scoreChunk 0x473 6 = 145950896481761999183637312000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem checked63 : computedScore 0x473 < 0 := by
  rw [← sumChunks, checked63_0, checked63_1, checked63_2, checked63_3, checked63_4, checked63_5, checked63_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
