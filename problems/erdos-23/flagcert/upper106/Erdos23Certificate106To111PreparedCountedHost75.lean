import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked75_0 : scoreChunk 0x84073 0 = 0 := by
  decide +kernel

theorem checked75_1 : scoreChunk 0x84073 1 = -25027524132322545089068800 := by
  decide +kernel

theorem checked75_2 : scoreChunk 0x84073 2 = 27705483649883556063648000 := by
  decide +kernel

theorem checked75_3 : scoreChunk 0x84073 3 = -2678161127795780345836800 := by
  decide +kernel

theorem checked75_4 : scoreChunk 0x84073 4 = 0 := by
  decide +kernel
theorem checked75 : computedScore 0x84073 < 0 := by
  rw [← sumChunks, checked75_0, checked75_1, checked75_2, checked75_3, checked75_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
