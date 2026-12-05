import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue4_4 : scoreChunk 0xc021 4 = -260061478504266453108441399360000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue4_5 : scoreChunk 0xc021 5 = -81572226967369469229455541600000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
