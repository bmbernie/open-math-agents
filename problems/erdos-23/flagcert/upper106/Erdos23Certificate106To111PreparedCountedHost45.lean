import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked45_0 : scoreChunk 0x8713 0 = 7479495836158995610132800 := by
  decide +kernel

theorem checked45_1 : scoreChunk 0x8713 1 = 21039385297459424697830400 := by
  decide +kernel

theorem checked45_2 : scoreChunk 0x8713 2 = -10790109876637778752425600 := by
  decide +kernel

theorem checked45_3 : scoreChunk 0x8713 3 = -20431523600609031918921600 := by
  decide +kernel

theorem checked45_4 : scoreChunk 0x8713 4 = 2702550527077448112384000 := by
  decide +kernel
theorem checked45 : computedScore 0x8713 < 0 := by
  rw [← sumChunks, checked45_0, checked45_1, checked45_2, checked45_3, checked45_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
