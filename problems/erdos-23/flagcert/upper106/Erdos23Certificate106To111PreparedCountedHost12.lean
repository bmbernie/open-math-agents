import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked12_0 : scoreChunk 0x80861 0 = -54286818874284614978076000 := by
  decide +kernel

theorem checked12_1 : scoreChunk 0x80861 1 = 34731056501198250438720000 := by
  decide +kernel

theorem checked12_2 : scoreChunk 0x80861 2 = 17260788282616533879360000 := by
  decide +kernel

theorem checked12_3 : scoreChunk 0x80861 3 = 2294772520000777989398400 := by
  decide +kernel

theorem checked12_4 : scoreChunk 0x80861 4 = 0 := by
  decide +kernel
theorem checked12 : computedScore 0x80861 < 0 := by
  rw [← sumChunks, checked12_0, checked12_1, checked12_2, checked12_3, checked12_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
