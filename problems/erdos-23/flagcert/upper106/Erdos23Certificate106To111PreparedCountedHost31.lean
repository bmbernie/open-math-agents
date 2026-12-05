import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked31_0 : scoreChunk 0x8408b 0 = 0 := by
  decide +kernel

theorem checked31_1 : scoreChunk 0x8408b 1 = -56360597993754943844620800 := by
  decide +kernel

theorem checked31_2 : scoreChunk 0x8408b 2 = 21281518231399942039449600 := by
  decide +kernel

theorem checked31_3 : scoreChunk 0x8408b 3 = 35078878136856975386779200 := by
  decide +kernel

theorem checked31_4 : scoreChunk 0x8408b 4 = 0 := by
  decide +kernel
theorem checked31 : computedScore 0x8408b < 0 := by
  rw [← sumChunks, checked31_0, checked31_1, checked31_2, checked31_3, checked31_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
