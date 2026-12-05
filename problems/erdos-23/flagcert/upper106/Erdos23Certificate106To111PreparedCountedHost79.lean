import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked79_0 : scoreChunk 0x24873 0 = -6472196347993054183704000 := by
  decide +kernel

theorem checked79_1 : scoreChunk 0x24873 1 = -9079113777651907650523200 := by
  decide +kernel

theorem checked79_2 : scoreChunk 0x24873 2 = 1898219522076465151891200 := by
  decide +kernel

theorem checked79_3 : scoreChunk 0x24873 3 = 13652889021158720062749600 := by
  decide +kernel

theorem checked79_4 : scoreChunk 0x24873 4 = 0 := by
  decide +kernel
theorem checked79 : computedScore 0x24873 < 0 := by
  rw [← sumChunks, checked79_0, checked79_1, checked79_2, checked79_3, checked79_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
