import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK16 : Erdos23Certificate85To86PaddedReplay.valid 0x4b 0x1020409e = true := by
  decide +kernel

theorem chunkValue16_0 : scoreChunk 0x4b 0 = -1207709201469133440000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem chunkValue16_1 : scoreChunk 0x4b 1 = 115854994279126872000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem chunkValue16_2 : scoreChunk 0x4b 2 = -18865977620741825582498434560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem chunkValue16_3 : scoreChunk 0x4b 3 = 623411633212830769111675073280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem chunkValue16_4 : scoreChunk 0x4b 4 = 131206045584314459571372141120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem chunkValue16_5 : scoreChunk 0x4b 5 = 316813572963146467848145635360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem chunkValue16_6 : scoreChunk 0x4b 6 = 39146446963826865136237357440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem chunkValue16_7 : scoreChunk 0x4b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem chunkValue16_8 : scoreChunk 0x4b 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4b 0x1020409e _ paddedOK16]
  decide +kernel

theorem checked16 : compactScore 0x4b < 0 := by
  rw [← sumChunks, chunkValue16_0, chunkValue16_1, chunkValue16_2, chunkValue16_3, chunkValue16_4, chunkValue16_5, chunkValue16_6, chunkValue16_7, chunkValue16_8]
  decide +kernel

end Erdos23Certificate85To86Counted
