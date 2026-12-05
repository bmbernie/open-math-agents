import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK23 : Erdos23Certificate85To86PaddedReplay.valid 0x10084b 0x82101020509e = true := by
  decide +kernel

theorem chunkValue23_0 : scoreChunk 0x10084b 0 = 9216209216280528000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem chunkValue23_1 : scoreChunk 0x10084b 1 = 1208370589557516000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem chunkValue23_2 : scoreChunk 0x10084b 2 = -13565906017871532149752583040000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem chunkValue23_3 : scoreChunk 0x10084b 3 = -130358512269388936165897091520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem chunkValue23_4 : scoreChunk 0x10084b 4 = -205319217436142135951145240720000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem chunkValue23_5 : scoreChunk 0x10084b 5 = 130958556205518803115064861920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem chunkValue23_6 : scoreChunk 0x10084b 6 = 133021600894997701876652715360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem chunkValue23_7 : scoreChunk 0x10084b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem chunkValue23_8 : scoreChunk 0x10084b 8 = 74696633209418786952338937600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10084b 0x82101020509e _ paddedOK23]
  decide +kernel

theorem checked23 : compactScore 0x10084b < 0 := by
  rw [← sumChunks, chunkValue23_0, chunkValue23_1, chunkValue23_2, chunkValue23_3, chunkValue23_4, chunkValue23_5, chunkValue23_6, chunkValue23_7, chunkValue23_8]
  decide +kernel

end Erdos23Certificate85To86Counted
