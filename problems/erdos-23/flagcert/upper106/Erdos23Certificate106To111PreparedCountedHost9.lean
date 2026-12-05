import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked9_0 : scoreChunk 0x20461 0 = -12224123911681810816958400 := by
  decide +kernel

theorem checked9_1 : scoreChunk 0x20461 1 = -37032806025674549943494400 := by
  decide +kernel

theorem checked9_2 : scoreChunk 0x20461 2 = 0 := by
  decide +kernel

theorem checked9_3 : scoreChunk 0x20461 3 = 49256728067262331465219200 := by
  decide +kernel

theorem checked9_4 : scoreChunk 0x20461 4 = 0 := by
  decide +kernel
theorem checked9 : computedScore 0x20461 < 0 := by
  rw [← sumChunks, checked9_0, checked9_1, checked9_2, checked9_3, checked9_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
