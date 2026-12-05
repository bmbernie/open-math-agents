import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue92_0 : scoreChunk 0x1009b3 0 = -108077889151507968000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue92_1 : scoreChunk 0x1009b3 1 = 191594193410987136000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue92_2 : scoreChunk 0x1009b3 2 = -151066548744098989796474359680000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue92_3 : scoreChunk 0x1009b3 3 = 163290525520639349011126479840000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue92_4 : scoreChunk 0x1009b3 4 = 36211781987250993437118678720000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue92_5 : scoreChunk 0x1009b3 5 = -202974776886761718892970883120000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue92_6 : scoreChunk 0x1009b3 6 = -25963671977750260610657802540000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue92_7 : scoreChunk 0x1009b3 7 = 29490787581024344510143107900000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue92_8 : scoreChunk 0x1009b3 8 = 67353612229198282712245012800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked92 : compactScore 0x1009b3 < 0 := by
  rw [← sumChunks, chunkValue92_0, chunkValue92_1, chunkValue92_2, chunkValue92_3, chunkValue92_4, chunkValue92_5, chunkValue92_6, chunkValue92_7, chunkValue92_8]
  decide +kernel

end Erdos23Certificate85To86Counted
