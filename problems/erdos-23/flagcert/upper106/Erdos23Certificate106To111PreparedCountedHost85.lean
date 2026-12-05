import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked85_0 : scoreChunk 0x85b3 0 = 0 := by
  decide +kernel

theorem checked85_1 : scoreChunk 0x85b3 1 = -36567329437646484671990400 := by
  decide +kernel

theorem checked85_2 : scoreChunk 0x85b3 2 = -24438379237523459805686400 := by
  decide +kernel

theorem checked85_3 : scoreChunk 0x85b3 3 = 60622946486870120114059200 := by
  decide +kernel

theorem checked85_4 : scoreChunk 0x85b3 4 = 382560534729903558240000 := by
  decide +kernel
theorem checked85 : computedScore 0x85b3 < 0 := by
  rw [← sumChunks, checked85_0, checked85_1, checked85_2, checked85_3, checked85_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
