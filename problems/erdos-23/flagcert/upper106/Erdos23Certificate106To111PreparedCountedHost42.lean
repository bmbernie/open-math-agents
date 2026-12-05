import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked42_0 : scoreChunk 0x313 0 = -154401070035709403559408000 := by
  decide +kernel

theorem checked42_1 : scoreChunk 0x313 1 = 0 := by
  decide +kernel

theorem checked42_2 : scoreChunk 0x313 2 = 0 := by
  decide +kernel

theorem checked42_3 : scoreChunk 0x313 3 = 154400868461659758978624000 := by
  decide +kernel

theorem checked42_4 : scoreChunk 0x313 4 = 0 := by
  decide +kernel
theorem checked42 : computedScore 0x313 < 0 := by
  rw [← sumChunks, checked42_0, checked42_1, checked42_2, checked42_3, checked42_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
