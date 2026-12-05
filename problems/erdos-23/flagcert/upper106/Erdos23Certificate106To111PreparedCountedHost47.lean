import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked47_0 : scoreChunk 0x40713 0 = -42026902744468024386508800 := by
  decide +kernel

theorem checked47_1 : scoreChunk 0x40713 1 = 48123012269736088444046400 := by
  decide +kernel

theorem checked47_2 : scoreChunk 0x40713 2 = 932629457593043596449600 := by
  decide +kernel

theorem checked47_3 : scoreChunk 0x40713 3 = -7028940454705498476004800 := by
  decide +kernel

theorem checked47_4 : scoreChunk 0x40713 4 = 0 := by
  decide +kernel
theorem checked47 : computedScore 0x40713 < 0 := by
  rw [← sumChunks, checked47_0, checked47_1, checked47_2, checked47_3, checked47_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
