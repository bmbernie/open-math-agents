import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK28 : Erdos23Certificate85To86PaddedReplay.valid 0x4108b 0x20202828488e = true := by
  decide +kernel

theorem chunkValue28_0 : scoreChunk 0x4108b 0 = -907295927414184000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem chunkValue28_1 : scoreChunk 0x4108b 1 = -121258996183643472000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem chunkValue28_2 : scoreChunk 0x4108b 2 = 390141342614863177869928320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem chunkValue28_3 : scoreChunk 0x4108b 3 = -197079513401412490611789180000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem chunkValue28_4 : scoreChunk 0x4108b 4 = 243770684497979348980610469360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem chunkValue28_5 : scoreChunk 0x4108b 5 = 34464123271756114074059866560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem chunkValue28_6 : scoreChunk 0x4108b 6 = 22217136709848261469768695600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem chunkValue28_7 : scoreChunk 0x4108b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem chunkValue28_8 : scoreChunk 0x4108b 8 = 18261325705471138186273875960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4108b 0x20202828488e _ paddedOK28]
  decide +kernel

theorem checked28 : compactScore 0x4108b < 0 := by
  rw [← sumChunks, chunkValue28_0, chunkValue28_1, chunkValue28_2, chunkValue28_3, chunkValue28_4, chunkValue28_5, chunkValue28_6, chunkValue28_7, chunkValue28_8]
  decide +kernel

end Erdos23Certificate85To86Counted
