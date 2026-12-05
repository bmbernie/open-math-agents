import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK91 : Erdos23Certificate85To86PaddedReplay.valid 0x209b3 0x101060d65c86 = true := by
  decide +kernel

theorem chunkValue91_0 : scoreChunk 0x209b3 0 = 1037203588044106560000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem chunkValue91_1 : scoreChunk 0x209b3 1 = -336482803701159192000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem chunkValue91_2 : scoreChunk 0x209b3 2 = 660780541555700630875903128960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem chunkValue91_3 : scoreChunk 0x209b3 3 = -885749073976727385745048565760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem chunkValue91_4 : scoreChunk 0x209b3 4 = -121618237882196132496467737920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem chunkValue91_5 : scoreChunk 0x209b3 5 = -681040034284246283194723153440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem chunkValue91_6 : scoreChunk 0x209b3 6 = 147232714933363895002258050960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem chunkValue91_7 : scoreChunk 0x209b3 7 = 20898865056399164942903472600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem chunkValue91_8 : scoreChunk 0x209b3 8 = 158632279469944743349774641600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x209b3 0x101060d65c86 _ paddedOK91]
  decide +kernel

theorem checked91 : compactScore 0x209b3 < 0 := by
  rw [← sumChunks, chunkValue91_0, chunkValue91_1, chunkValue91_2, chunkValue91_3, chunkValue91_4, chunkValue91_5, chunkValue91_6, chunkValue91_7, chunkValue91_8]
  decide +kernel

end Erdos23Certificate85To86Counted
