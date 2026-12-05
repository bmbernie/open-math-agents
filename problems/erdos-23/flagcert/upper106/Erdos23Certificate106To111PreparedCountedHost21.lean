import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked21_0 : scoreChunk 0x1084b 0 = -10159176467902339059014400 := by
  decide +kernel

theorem checked21_1 : scoreChunk 0x1084b 1 = -48525450432857665519296000 := by
  decide +kernel

theorem checked21_2 : scoreChunk 0x1084b 2 = 0 := by
  decide +kernel

theorem checked21_3 : scoreChunk 0x1084b 3 = 55981874750896141889059200 := by
  decide +kernel

theorem checked21_4 : scoreChunk 0x1084b 4 = 2702550527077448112384000 := by
  decide +kernel
theorem checked21 : computedScore 0x1084b < 0 := by
  rw [← sumChunks, checked21_0, checked21_1, checked21_2, checked21_3, checked21_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
