import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked6_0 : scoreChunk 0x461 0 = 27425683687768274855284800 := by
  decide +kernel

theorem checked6_1 : scoreChunk 0x461 1 = -52586291235437761472692800 := by
  decide +kernel

theorem checked6_2 : scoreChunk 0x461 2 = 0 := by
  decide +kernel

theorem checked6_3 : scoreChunk 0x461 3 = 25160405992582415737814400 := by
  decide +kernel

theorem checked6_4 : scoreChunk 0x461 4 = 0 := by
  decide +kernel
theorem checked6 : computedScore 0x461 < 0 := by
  rw [← sumChunks, checked6_0, checked6_1, checked6_2, checked6_3, checked6_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
