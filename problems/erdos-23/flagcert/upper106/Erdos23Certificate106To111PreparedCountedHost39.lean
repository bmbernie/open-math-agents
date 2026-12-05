import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked39_0 : scoreChunk 0xe113 0 = 26091772503442662867219600 := by
  decide +kernel

theorem checked39_1 : scoreChunk 0xe113 1 = -33491060902522900184707200 := by
  decide +kernel

theorem checked39_2 : scoreChunk 0xe113 2 = -20547958537179395353300800 := by
  decide +kernel

theorem checked39_3 : scoreChunk 0xe113 3 = 27947045088597969785280000 := by
  decide +kernel

theorem checked39_4 : scoreChunk 0xe113 4 = 0 := by
  decide +kernel
theorem checked39 : computedScore 0xe113 < 0 := by
  rw [← sumChunks, checked39_0, checked39_1, checked39_2, checked39_3, checked39_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
