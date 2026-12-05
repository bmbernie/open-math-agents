import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked48_0 : scoreChunk 0x100713 0 = -114470177842199438259784800 := by
  decide +kernel

theorem checked48_1 : scoreChunk 0x100713 1 = 107947990948253040841411200 := by
  decide +kernel

theorem checked48_2 : scoreChunk 0x100713 2 = 6521985249991541148033600 := by
  decide +kernel

theorem checked48_3 : scoreChunk 0x100713 3 = 0 := by
  decide +kernel

theorem checked48_4 : scoreChunk 0x100713 4 = 0 := by
  decide +kernel
theorem checked48 : computedScore 0x100713 < 0 := by
  rw [← sumChunks, checked48_0, checked48_1, checked48_2, checked48_3, checked48_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
