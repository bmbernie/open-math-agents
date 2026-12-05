import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK85 : Erdos23Certificate85To86PaddedReplay.valid 0x85b3 0x40860c64ce6 = true := by
  decide +kernel

theorem chunkValue85_0 : scoreChunk 0x85b3 0 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem chunkValue85_1 : scoreChunk 0x85b3 1 = 59126146016597352000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem chunkValue85_2 : scoreChunk 0x85b3 2 = 435006964621590084539714384640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem chunkValue85_3 : scoreChunk 0x85b3 3 = -355049858531934918806845406400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem chunkValue85_4 : scoreChunk 0x85b3 4 = -42363526825428859873517476320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem chunkValue85_5 : scoreChunk 0x85b3 5 = -79037717941521611514162597600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem chunkValue85_6 : scoreChunk 0x85b3 6 = 146649024318965386369214873040000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem chunkValue85_7 : scoreChunk 0x85b3 7 = -164473656761442604326197998320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem chunkValue85_8 : scoreChunk 0x85b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x85b3 0x40860c64ce6 _ paddedOK85]
  decide +kernel

theorem checked85 : compactScore 0x85b3 < 0 := by
  rw [← sumChunks, chunkValue85_0, chunkValue85_1, chunkValue85_2, chunkValue85_3, chunkValue85_4, chunkValue85_5, chunkValue85_6, chunkValue85_7, chunkValue85_8]
  decide +kernel

end Erdos23Certificate85To86Counted
