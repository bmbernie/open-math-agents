import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked94_0 : scoreChunk 0x99b3 0 = 3373945913071605506304000 := by
  decide +kernel

theorem checked94_1 : scoreChunk 0x99b3 1 = -69062150958414726568881600 := by
  decide +kernel

theorem checked94_2 : scoreChunk 0x99b3 2 = 41062937716522473390189600 := by
  decide +kernel

theorem checked94_3 : scoreChunk 0x99b3 3 = 17193715461454789968124800 := by
  decide +kernel

theorem checked94_4 : scoreChunk 0x99b3 4 = 7431350297774140645593600 := by
  decide +kernel
theorem checked94 : computedScore 0x99b3 < 0 := by
  rw [← sumChunks, checked94_0, checked94_1, checked94_2, checked94_3, checked94_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
