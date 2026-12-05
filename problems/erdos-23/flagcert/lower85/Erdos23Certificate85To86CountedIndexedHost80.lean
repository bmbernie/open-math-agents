import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK80 : Erdos23Certificate85To86PaddedReplay.valid 0x34873 0x189210d27496 = true := by
  decide +kernel

theorem chunkValue80_0 : scoreChunk 0x34873 0 = 2750637629933424000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem chunkValue80_1 : scoreChunk 0x34873 1 = 7511360252740344000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem chunkValue80_2 : scoreChunk 0x34873 2 = -746483390517131061734753573760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem chunkValue80_3 : scoreChunk 0x34873 3 = 512702919912894696439745528160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem chunkValue80_4 : scoreChunk 0x34873 4 = 55486669475676136694035430160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem chunkValue80_5 : scoreChunk 0x34873 5 = 80328536003961097140648507840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem chunkValue80_6 : scoreChunk 0x34873 6 = 79897025182016850372238281300000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem chunkValue80_7 : scoreChunk 0x34873 7 = -17748029030265386548618382460000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem chunkValue80_8 : scoreChunk 0x34873 8 = 25411920089509918128487775760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x34873 0x189210d27496 _ paddedOK80]
  decide +kernel

theorem checked80 : compactScore 0x34873 < 0 := by
  rw [← sumChunks, chunkValue80_0, chunkValue80_1, chunkValue80_2, chunkValue80_3, chunkValue80_4, chunkValue80_5, chunkValue80_6, chunkValue80_7, chunkValue80_8]
  decide +kernel

end Erdos23Certificate85To86Counted
