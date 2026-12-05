import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK68 : Erdos23Certificate85To86PaddedReplay.valid 0x180473 0xc20c10c244b6 = true := by
  decide +kernel

theorem chunkValue68_0 : scoreChunk 0x180473 0 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem chunkValue68_1 : scoreChunk 0x180473 1 = 235099624529030184000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem chunkValue68_2 : scoreChunk 0x180473 2 = -939276832188948904132663104000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem chunkValue68_3 : scoreChunk 0x180473 3 = -428696198458114569354152161920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem chunkValue68_4 : scoreChunk 0x180473 4 = 116501885532547404197036984640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem chunkValue68_5 : scoreChunk 0x180473 5 = 111431560730241927418201838880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem chunkValue68_6 : scoreChunk 0x180473 6 = 780132037579598765763321238080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem chunkValue68_7 : scoreChunk 0x180473 7 = 44189364348341689076197955280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem chunkValue68_8 : scoreChunk 0x180473 8 = 80476345898658198216349776000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x180473 0xc20c10c244b6 _ paddedOK68]
  decide +kernel

theorem checked68 : compactScore 0x180473 < 0 := by
  rw [← sumChunks, chunkValue68_0, chunkValue68_1, chunkValue68_2, chunkValue68_3, chunkValue68_4, chunkValue68_5, chunkValue68_6, chunkValue68_7, chunkValue68_8]
  decide +kernel

end Erdos23Certificate85To86Counted
