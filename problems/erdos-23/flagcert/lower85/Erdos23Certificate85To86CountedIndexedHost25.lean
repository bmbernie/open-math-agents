import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK25 : Erdos23Certificate85To86PaddedReplay.valid 0x88b 0x102020588e = true := by
  decide +kernel

theorem chunkValue25_0 : scoreChunk 0x88b 0 = 953018148134961216000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem chunkValue25_1 : scoreChunk 0x88b 1 = -353036859232093344000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem chunkValue25_2 : scoreChunk 0x88b 2 = -13502265943656546441310020480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem chunkValue25_3 : scoreChunk 0x88b 3 = -497918530000410685138044404640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem chunkValue25_4 : scoreChunk 0x88b 4 = -474651734565408494358176922240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem chunkValue25_5 : scoreChunk 0x88b 5 = 485865595816001943862190935680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem chunkValue25_6 : scoreChunk 0x88b 6 = -99917011057991769253315999680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem chunkValue25_7 : scoreChunk 0x88b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem chunkValue25_8 : scoreChunk 0x88b 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x88b 0x102020588e _ paddedOK25]
  decide +kernel

theorem checked25 : compactScore 0x88b < 0 := by
  rw [← sumChunks, chunkValue25_0, chunkValue25_1, chunkValue25_2, chunkValue25_3, chunkValue25_4, chunkValue25_5, chunkValue25_6, chunkValue25_7, chunkValue25_8]
  decide +kernel

end Erdos23Certificate85To86Counted
