import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK26 : Erdos23Certificate85To86PaddedReplay.valid 0x2088b 0x10102030588e = true := by
  decide +kernel

theorem chunkValue26_0 : scoreChunk 0x2088b 0 = -75038920806027024000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem chunkValue26_1 : scoreChunk 0x2088b 1 = 78579689097005712000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem chunkValue26_2 : scoreChunk 0x2088b 2 = -6587882337628334485941327360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem chunkValue26_3 : scoreChunk 0x2088b 3 = -135743618458475229637816698240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem chunkValue26_4 : scoreChunk 0x2088b 4 = 168916591210195342111612014000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem chunkValue26_5 : scoreChunk 0x2088b 5 = 110493380942152918018039906560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem chunkValue26_6 : scoreChunk 0x2088b 6 = -139839740370873253386787021680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem chunkValue26_7 : scoreChunk 0x2088b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem chunkValue26_8 : scoreChunk 0x2088b 8 = -921605332803555139919847360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2088b 0x10102030588e _ paddedOK26]
  decide +kernel

theorem checked26 : compactScore 0x2088b < 0 := by
  rw [← sumChunks, chunkValue26_0, chunkValue26_1, chunkValue26_2, chunkValue26_3, chunkValue26_4, chunkValue26_5, chunkValue26_6, chunkValue26_7, chunkValue26_8]
  decide +kernel

end Erdos23Certificate85To86Counted
