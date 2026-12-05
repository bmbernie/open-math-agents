import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK35 : Erdos23Certificate85To86PaddedReplay.valid 0x2113 0x4044444486 = true := by
  decide +kernel

theorem chunkValue35_0 : scoreChunk 0x2113 0 = -44301669182461152000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem chunkValue35_1 : scoreChunk 0x2113 1 = 446952197550024936000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem chunkValue35_2 : scoreChunk 0x2113 2 = 453781416829848886312490880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem chunkValue35_3 : scoreChunk 0x2113 3 = -162431944096580114586356311200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem chunkValue35_4 : scoreChunk 0x2113 4 = -109078316510745413380478973120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem chunkValue35_5 : scoreChunk 0x2113 5 = -58483353670586615180049282720000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem chunkValue35_6 : scoreChunk 0x2113 6 = -82161742876209106331039584920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem chunkValue35_7 : scoreChunk 0x2113 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem chunkValue35_8 : scoreChunk 0x2113 8 = 8908772514587861796095624640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2113 0x4044444486 _ paddedOK35]
  decide +kernel

theorem checked35 : compactScore 0x2113 < 0 := by
  rw [← sumChunks, chunkValue35_0, chunkValue35_1, chunkValue35_2, chunkValue35_3, chunkValue35_4, chunkValue35_5, chunkValue35_6, chunkValue35_7, chunkValue35_8]
  decide +kernel

end Erdos23Certificate85To86Counted
