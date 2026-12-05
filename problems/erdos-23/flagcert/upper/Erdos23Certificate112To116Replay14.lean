import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value28_0 : scoreChunk 0x873 0 = -9263844493650816328091137536 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value28_1 : scoreChunk 0x873 1 = 2863181503547164800000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue28_6 : refined6 0x873 = 1313067278612177659954462464 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue28_7 : refined7 0x873 = -462888564465495712290249888 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue28_8 : refined8 0x873 = 5547775816525169648541984864 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value28_2 : scoreChunk 0x873 2 = 6397954530671851596206197440 := by
  rw [refined_eq, refinedValue28_6, refinedValue28_7, refinedValue28_8]
  decide +kernel

theorem checked28 : computedScore 0x873 < 0 := by
  rw [← sumChunks, value28_0, value28_1, value28_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value29_0 : scoreChunk 0x2073 0 = 4267121079418537804069969440 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value29_1 : scoreChunk 0x2073 1 = -5618416290830703360000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue29_6 : refined6 0x2073 = -11349575969425665118396869312 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue29_7 : refined7 0x2073 = 9946145986610473796002300608 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue29_8 : refined8 0x2073 = 2752016207223728831474930688 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value29_2 : scoreChunk 0x2073 2 = 1348586224408537509080361984 := by
  rw [refined_eq, refinedValue29_6, refinedValue29_7, refinedValue29_8]
  decide +kernel

theorem checked29 : computedScore 0x2073 < 0 := by
  rw [← sumChunks, value29_0, value29_1, value29_2]
  decide +kernel

end Erdos23Certificate112To116
