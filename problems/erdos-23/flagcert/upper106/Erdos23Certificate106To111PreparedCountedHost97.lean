import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked97_0 : scoreChunk 0x499b3 0 = 0 := by
  decide +kernel

theorem checked97_1 : scoreChunk 0x499b3 1 = -27882059410691474533219200 := by
  decide +kernel

theorem checked97_2 : scoreChunk 0x499b3 2 = -23055328712932092368548800 := by
  decide +kernel

theorem checked97_3 : scoreChunk 0x499b3 3 = 52353012143083492272672000 := by
  decide +kernel

theorem checked97_4 : scoreChunk 0x499b3 4 = -1415825706806250353073600 := by
  decide +kernel
theorem checked97 : computedScore 0x499b3 < 0 := by
  rw [← sumChunks, checked97_0, checked97_1, checked97_2, checked97_3, checked97_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
