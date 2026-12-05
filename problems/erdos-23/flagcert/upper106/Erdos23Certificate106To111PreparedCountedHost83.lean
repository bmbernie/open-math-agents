import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked83_0 : scoreChunk 0x1001b3 0 = -499579508776659292320000 := by
  decide +kernel

theorem checked83_1 : scoreChunk 0x1001b3 1 = 62449019630975801351030400 := by
  decide +kernel

theorem checked83_2 : scoreChunk 0x1001b3 2 = 2262449914714824713952000 := by
  decide +kernel

theorem checked83_3 : scoreChunk 0x1001b3 3 = -64212091341981032608785600 := by
  decide +kernel

theorem checked83_4 : scoreChunk 0x1001b3 4 = 0 := by
  decide +kernel
theorem checked83 : computedScore 0x1001b3 < 0 := by
  rw [← sumChunks, checked83_0, checked83_1, checked83_2, checked83_3, checked83_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
