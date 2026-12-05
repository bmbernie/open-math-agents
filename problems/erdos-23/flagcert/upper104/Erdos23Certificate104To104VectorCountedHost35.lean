import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK35 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x2113 0x4044444486 = true := by
  decide +kernel

theorem checked35_0 : scoreChunk 0x2113 0 = 15497260528204224000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem checked35_1 : scoreChunk 0x2113 1 = -1242008639283480974596441396800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem checked35_2 : scoreChunk 0x2113 2 = -696610662150048132643833600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem checked35_3 : scoreChunk 0x2113 3 = 29674795531627050107786683200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem checked35_4 : scoreChunk 0x2113 4 = 298829362501365751590449191200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem checked35_5 : scoreChunk 0x2113 5 = 829482417271370061724716945600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem checked35_6 : scoreChunk 0x2113 6 = 69210650575330181644016505600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem checked35 : computedScore 0x2113 < 0 := by
  rw [← sumChunks, checked35_0, checked35_1, checked35_2, checked35_3, checked35_4, checked35_5, checked35_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
