import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked10_0 : scoreChunk 0x861 0 = 54870022097112086727367200 := by
  decide +kernel

theorem checked10_1 : scoreChunk 0x861 1 = 2564623943060042410300800 := by
  decide +kernel

theorem checked10_2 : scoreChunk 0x861 2 = 0 := by
  decide +kernel

theorem checked10_3 : scoreChunk 0x861 3 = -57434847915565918992489600 := by
  decide +kernel

theorem checked10_4 : scoreChunk 0x861 4 = 0 := by
  decide +kernel
theorem checked10 : computedScore 0x861 < 0 := by
  rw [← sumChunks, checked10_0, checked10_1, checked10_2, checked10_3, checked10_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
