import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked28_0 : scoreChunk 0x4108b 0 = -12981502869260491702947600 := by
  decide +kernel

theorem checked28_1 : scoreChunk 0x4108b 1 = -4886891216793184075200000 := by
  decide +kernel

theorem checked28_2 : scoreChunk 0x4108b 2 = 21970528127364135386275200 := by
  decide +kernel

theorem checked28_3 : scoreChunk 0x4108b 3 = -4102335506197113344294400 := by
  decide +kernel

theorem checked28_4 : scoreChunk 0x4108b 4 = 0 := by
  decide +kernel
theorem checked28 : computedScore 0x4108b < 0 := by
  rw [← sumChunks, checked28_0, checked28_1, checked28_2, checked28_3, checked28_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
