import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked23_0 : scoreChunk 0x10084b 0 = -5149445887517410891701600 := by
  decide +kernel

theorem checked23_1 : scoreChunk 0x10084b 1 = -9834413291680514450277600 := by
  decide +kernel

theorem checked23_2 : scoreChunk 0x10084b 2 = 20756937072951919160064000 := by
  decide +kernel

theorem checked23_3 : scoreChunk 0x10084b 3 = -7226050143080707976184000 := by
  decide +kernel

theorem checked23_4 : scoreChunk 0x10084b 4 = 1452770636017370401420800 := by
  decide +kernel
theorem checked23 : computedScore 0x10084b < 0 := by
  rw [← sumChunks, checked23_0, checked23_1, checked23_2, checked23_3, checked23_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
