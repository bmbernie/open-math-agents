import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue100_0 : scoreChunk 0x825b3 0 = 9287129617243632000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue100_1 : scoreChunk 0x825b3 1 = -167221102701457728000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue100_2 : scoreChunk 0x825b3 2 = -430339181958398661734753573760000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue100_3 : scoreChunk 0x825b3 3 = 24266146932238847628330011520000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue100_4 : scoreChunk 0x825b3 4 = 385787343248003297649816139680000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue100_5 : scoreChunk 0x825b3 5 = 253518532722042515861931597600000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue100_6 : scoreChunk 0x825b3 6 = 14944951569393028632537017160000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue100_7 : scoreChunk 0x825b3 7 = -32284654102442715189075810720000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue100_8 : scoreChunk 0x825b3 8 = -58101704947494233503233497280000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked100 : compactScore 0x825b3 < 0 := by
  rw [← sumChunks, chunkValue100_0, chunkValue100_1, chunkValue100_2, chunkValue100_3, chunkValue100_4, chunkValue100_5, chunkValue100_6, chunkValue100_7, chunkValue100_8]
  decide +kernel

end Erdos23Certificate85To86Counted
