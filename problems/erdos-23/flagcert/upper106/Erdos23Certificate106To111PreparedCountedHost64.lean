import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked64_0 : scoreChunk 0x8473 0 = 1925232136646989033555200 := by
  decide +kernel

theorem checked64_1 : scoreChunk 0x8473 1 = -3451382917211100624038400 := by
  decide +kernel

theorem checked64_2 : scoreChunk 0x8473 2 = 33228099378626809679136000 := by
  decide +kernel

theorem checked64_3 : scoreChunk 0x8473 3 = -29452935638396009350718400 := by
  decide +kernel

theorem checked64_4 : scoreChunk 0x8473 4 = -2249214407583586642900800 := by
  decide +kernel
theorem checked64 : computedScore 0x8473 < 0 := by
  rw [← sumChunks, checked64_0, checked64_1, checked64_2, checked64_3, checked64_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
