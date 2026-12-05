import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked20_0 : scoreChunk 0x84b 0 = 30347213532088328272468800 := by
  decide +kernel

theorem checked20_1 : scoreChunk 0x84b 1 = -31145522147607084756813600 := by
  decide +kernel

theorem checked20_2 : scoreChunk 0x84b 2 = 0 := by
  decide +kernel

theorem checked20_3 : scoreChunk 0x84b 3 = -654663488085793020060000 := by
  decide +kernel

theorem checked20_4 : scoreChunk 0x84b 4 = 1452770636017370401420800 := by
  decide +kernel
theorem checked20 : computedScore 0x84b < 0 := by
  rw [← sumChunks, checked20_0, checked20_1, checked20_2, checked20_3, checked20_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
