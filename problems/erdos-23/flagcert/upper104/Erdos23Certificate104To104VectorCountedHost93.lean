import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK93 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x19b3 0x3060ce5c86 = true := by
  decide +kernel

theorem checked93_0 : scoreChunk 0x19b3 0 = -240394318979544576000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x19b3 0x3060ce5c86 _ paddedOK93]
  decide +kernel

theorem checked93_1 : scoreChunk 0x19b3 1 = 221972869870577548524271008000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x19b3 0x3060ce5c86 _ paddedOK93]
  decide +kernel

theorem checked93_2 : scoreChunk 0x19b3 2 = -1496166500704361949738342144000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x19b3 0x3060ce5c86 _ paddedOK93]
  decide +kernel

theorem checked93_3 : scoreChunk 0x19b3 3 = -113060075121100800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x19b3 0x3060ce5c86 _ paddedOK93]
  decide +kernel

theorem checked93_4 : scoreChunk 0x19b3 4 = 1889751690389122560000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x19b3 0x3060ce5c86 _ paddedOK93]
  decide +kernel

theorem checked93_5 : scoreChunk 0x19b3 5 = 1287826473130399032952555526400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x19b3 0x3060ce5c86 _ paddedOK93]
  decide +kernel

theorem checked93_6 : scoreChunk 0x19b3 6 = -1549940912544044492580348979200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x19b3 0x3060ce5c86 _ paddedOK93]
  decide +kernel

theorem checked93 : computedScore 0x19b3 < 0 := by
  rw [← sumChunks, checked93_0, checked93_1, checked93_2, checked93_3, checked93_4, checked93_5, checked93_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
