import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK27 : Erdos23Certificate85To86PaddedReplay.valid 0x108b 0x202028488e = true := by
  decide +kernel

theorem chunkValue27_0 : scoreChunk 0x108b 0 = -52344382335764904000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem chunkValue27_1 : scoreChunk 0x108b 1 = 285818457944183472000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem chunkValue27_2 : scoreChunk 0x108b 2 = -6524242263413348777498764800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem chunkValue27_3 : scoreChunk 0x108b 3 = -115058739547440478720299600000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem chunkValue27_4 : scoreChunk 0x108b 4 = 24714147140865394355293975440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem chunkValue27_5 : scoreChunk 0x108b 5 = -42764027411832505648440611040000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem chunkValue27_6 : scoreChunk 0x108b 6 = -100070583684274654589581969680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem chunkValue27_7 : scoreChunk 0x108b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem chunkValue27_8 : scoreChunk 0x108b 8 = 6087108568490379395424625320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x108b 0x202028488e _ paddedOK27]
  decide +kernel

theorem checked27 : compactScore 0x108b < 0 := by
  rw [← sumChunks, chunkValue27_0, chunkValue27_1, chunkValue27_2, chunkValue27_3, chunkValue27_4, chunkValue27_5, chunkValue27_6, chunkValue27_7, chunkValue27_8]
  decide +kernel

end Erdos23Certificate85To86Counted
