import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked26_0 : scoreChunk 0x2088b 0 = -2369683626210347827444800 := by
  decide +kernel

theorem checked26_1 : scoreChunk 0x2088b 1 = 1373097893520066095798400 := by
  decide +kernel

theorem checked26_2 : scoreChunk 0x2088b 2 = 102358495483210267996800 := by
  decide +kernel

theorem checked26_3 : scoreChunk 0x2088b 3 = 894025673206774558821600 := by
  decide +kernel

theorem checked26_4 : scoreChunk 0x2088b 4 = 0 := by
  decide +kernel
theorem checked26 : computedScore 0x2088b < 0 := by
  rw [← sumChunks, checked26_0, checked26_1, checked26_2, checked26_3, checked26_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
