import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue94_0 : scoreChunk 0x99b3 0 = -156418907530973472000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue94_1 : scoreChunk 0x99b3 1 = 89399929391864784000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue94_2 : scoreChunk 0x99b3 2 = 127473102217897014937623914880000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue94_3 : scoreChunk 0x99b3 3 = -661384618445408302032668277120000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue94_4 : scoreChunk 0x99b3 4 = 753769603356706984282164745200000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue94_5 : scoreChunk 0x99b3 5 = -176998733680883850931192184880000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue94_6 : scoreChunk 0x99b3 6 = -146869324682843128473277022160000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue94_7 : scoreChunk 0x99b3 7 = 170887053214148989550701009680000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue94_8 : scoreChunk 0x99b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked94 : compactScore 0x99b3 < 0 := by
  rw [← sumChunks, chunkValue94_0, chunkValue94_1, chunkValue94_2, chunkValue94_3, chunkValue94_4, chunkValue94_5, chunkValue94_6, chunkValue94_7, chunkValue94_8]
  decide +kernel

end Erdos23Certificate85To86Counted
