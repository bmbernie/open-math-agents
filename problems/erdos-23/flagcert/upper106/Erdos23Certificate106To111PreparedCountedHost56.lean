import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked56_0 : scoreChunk 0x61b13 0 = 0 := by
  decide +kernel

theorem checked56_1 : scoreChunk 0x61b13 1 = 110079557129263645068393600 := by
  decide +kernel

theorem checked56_2 : scoreChunk 0x61b13 2 = -10034719049876949560937600 := by
  decide +kernel

theorem checked56_3 : scoreChunk 0x61b13 3 = -100427600578719222000532800 := by
  decide +kernel

theorem checked56_4 : scoreChunk 0x61b13 4 = 382560534729903558240000 := by
  decide +kernel
theorem checked56 : computedScore 0x61b13 < 0 := by
  rw [← sumChunks, checked56_0, checked56_1, checked56_2, checked56_3, checked56_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
