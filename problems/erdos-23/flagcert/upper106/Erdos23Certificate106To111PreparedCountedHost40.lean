import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked40_0 : scoreChunk 0x36113 0 = 0 := by
  decide +kernel

theorem checked40_1 : scoreChunk 0x36113 1 = -38858049914361605706201600 := by
  decide +kernel

theorem checked40_2 : scoreChunk 0x36113 2 = 14079834220566649647240000 := by
  decide +kernel

theorem checked40_3 : scoreChunk 0x36113 3 = 24778013979043542627672000 := by
  decide +kernel

theorem checked40_4 : scoreChunk 0x36113 4 = 0 := by
  decide +kernel
theorem checked40 : computedScore 0x36113 < 0 := by
  rw [← sumChunks, checked40_0, checked40_1, checked40_2, checked40_3, checked40_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
