import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK38 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x6113 0xc244444486 = true := by
  decide +kernel

theorem checked38_0 : scoreChunk 0x6113 0 = 183582610662528000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem checked38_1 : scoreChunk 0x6113 1 = -911549299233568258098247104000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem checked38_2 : scoreChunk 0x6113 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem checked38_3 : scoreChunk 0x6113 3 = 133928503067859808020328123200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem checked38_4 : scoreChunk 0x6113 4 = -420306656461504231234441348800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem checked38_5 : scoreChunk 0x6113 5 = 1865376422147386413337121280000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem checked38_6 : scoreChunk 0x6113 6 = -667643313309435351429586214400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x6113 0xc244444486 _ paddedOK38]
  decide +kernel

theorem checked38 : computedScore 0x6113 < 0 := by
  rw [← sumChunks, checked38_0, checked38_1, checked38_2, checked38_3, checked38_4, checked38_5, checked38_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
