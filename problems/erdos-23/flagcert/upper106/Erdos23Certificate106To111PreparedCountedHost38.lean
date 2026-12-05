import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked38_0 : scoreChunk 0x6113 0 = -8892794787391841800017600 := by
  decide +kernel

theorem checked38_1 : scoreChunk 0x6113 1 = 0 := by
  decide +kernel

theorem checked38_2 : scoreChunk 0x6113 2 = -13915556357662849763275200 := by
  decide +kernel

theorem checked38_3 : scoreChunk 0x6113 3 = 22808149241267158739827200 := by
  decide +kernel

theorem checked38_4 : scoreChunk 0x6113 4 = 0 := by
  decide +kernel
theorem checked38 : computedScore 0x6113 < 0 := by
  rw [← sumChunks, checked38_0, checked38_1, checked38_2, checked38_3, checked38_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
