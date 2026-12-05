import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK72 : Erdos23Certificate85To86PaddedReplay.valid 0x2073 0x4014c24496 = true := by
  decide +kernel

theorem chunkValue72_0 : scoreChunk 0x2073 0 = 80495471445986520000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem chunkValue72_1 : scoreChunk 0x2073 1 = -199905974435680128000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem chunkValue72_2 : scoreChunk 0x2073 2 = 204591825590532131850247416960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem chunkValue72_3 : scoreChunk 0x2073 3 = -88933322271336909926118007680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem chunkValue72_4 : scoreChunk 0x2073 4 = -281102202612061885608963393600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem chunkValue72_5 : scoreChunk 0x2073 5 = 5168468491140124672037252640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem chunkValue72_6 : scoreChunk 0x2073 6 = 291011654262283149456431126880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem chunkValue72_7 : scoreChunk 0x2073 7 = 432477937081625516058146400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem chunkValue72_8 : scoreChunk 0x2073 8 = -11900590986037549572759961440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem checked72 : compactScore 0x2073 < 0 := by
  rw [← sumChunks, chunkValue72_0, chunkValue72_1, chunkValue72_2, chunkValue72_3, chunkValue72_4, chunkValue72_5, chunkValue72_6, chunkValue72_7, chunkValue72_8]
  decide +kernel

end Erdos23Certificate85To86Counted
