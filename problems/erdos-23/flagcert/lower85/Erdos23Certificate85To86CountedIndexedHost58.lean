import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK58 : Erdos23Certificate85To86PaddedReplay.valid 0x33 0xc24486 = true := by
  decide +kernel

theorem chunkValue58_0 : scoreChunk 0x33 0 = -310512381426301824000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem chunkValue58_1 : scoreChunk 0x33 1 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem chunkValue58_2 : scoreChunk 0x33 2 = -4909930260255430254875923200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem chunkValue58_3 : scoreChunk 0x33 3 = 550029031922766757777389832320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem chunkValue58_4 : scoreChunk 0x33 4 = -33058060846129571280084080640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem chunkValue58_5 : scoreChunk 0x33 5 = -445038994866511457251039791360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem chunkValue58_6 : scoreChunk 0x33 6 = 243348191922017144261772839520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem chunkValue58_7 : scoreChunk 0x33 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem chunkValue58_8 : scoreChunk 0x33 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x33 0xc24486 _ paddedOK58]
  decide +kernel

theorem checked58 : compactScore 0x33 < 0 := by
  rw [← sumChunks, chunkValue58_0, chunkValue58_1, chunkValue58_2, chunkValue58_3, chunkValue58_4, chunkValue58_5, chunkValue58_6, chunkValue58_7, chunkValue58_8]
  decide +kernel

end Erdos23Certificate85To86Counted
