import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked32_0 : scoreChunk 0x10408b 0 = -9888021437495070754543200 := by
  decide +kernel

theorem checked32_1 : scoreChunk 0x10408b 1 = 24342577725920484662563200 := by
  decide +kernel

theorem checked32_2 : scoreChunk 0x10408b 2 = 10777136201294891668411200 := by
  decide +kernel

theorem checked32_3 : scoreChunk 0x10408b 3 = -25231894316156357654018400 := by
  decide +kernel

theorem checked32_4 : scoreChunk 0x10408b 4 = 0 := by
  decide +kernel
theorem checked32 : computedScore 0x10408b < 0 := by
  rw [← sumChunks, checked32_0, checked32_1, checked32_2, checked32_3, checked32_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
