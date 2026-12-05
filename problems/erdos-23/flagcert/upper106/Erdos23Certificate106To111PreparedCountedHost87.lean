import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked87_0 : scoreChunk 0x405b3 0 = 10087559779552839262598400 := by
  decide +kernel

theorem checked87_1 : scoreChunk 0x405b3 1 = -7138211655883693250640000 := by
  decide +kernel

theorem checked87_2 : scoreChunk 0x405b3 2 = 11388399058794062082105600 := by
  decide +kernel

theorem checked87_3 : scoreChunk 0x405b3 3 = -14337948770798159862777600 := by
  decide +kernel

theorem checked87_4 : scoreChunk 0x405b3 4 = 0 := by
  decide +kernel
theorem checked87 : computedScore 0x405b3 < 0 := by
  rw [← sumChunks, checked87_0, checked87_1, checked87_2, checked87_3, checked87_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
