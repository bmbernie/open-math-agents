import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK65 : Erdos23Certificate85To86PaddedReplay.valid 0x10473 0x80810c264b6 = true := by
  decide +kernel

theorem chunkValue65_4 : scoreChunk 0x10473 4 = -133464103382330047233335555280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem chunkValue65_5 : scoreChunk 0x10473 5 = 117975359501083775548777827600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

end Erdos23Certificate85To86Counted
