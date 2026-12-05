import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked33_0 : scoreChunk 0x13 0 = 49821928367524445055926400 := by
  decide +kernel

theorem checked33_1 : scoreChunk 0x13 1 = 10383499238397782740992000 := by
  decide +kernel

theorem checked33_2 : scoreChunk 0x13 2 = 0 := by
  decide +kernel

theorem checked33_3 : scoreChunk 0x13 3 = -60205629411559409527152000 := by
  decide +kernel

theorem checked33_4 : scoreChunk 0x13 4 = 0 := by
  decide +kernel
theorem checked33 : computedScore 0x13 < 0 := by
  rw [← sumChunks, checked33_0, checked33_1, checked33_2, checked33_3, checked33_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
