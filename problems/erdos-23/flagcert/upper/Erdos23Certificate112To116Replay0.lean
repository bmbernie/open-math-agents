import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

theorem checked0 : computedScore 0x0 < 0 := negativeEmpty

set_option maxHeartbeats 0 in
private theorem value1_0 : scoreChunk 0x1 0 = -25469732422430433603791829504 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value1_1 : scoreChunk 0x1 1 = 2791098814831367040000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue1_6 : refined6 0x1 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue1_7 : refined7 0x1 = 10599154032150413837123873472 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue1_8 : refined8 0x1 = 12076773230212034279774509440 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value1_2 : scoreChunk 0x1 2 = 22675927262362448116898382912 := by
  rw [refined_eq, refinedValue1_6, refinedValue1_7, refinedValue1_8]
  decide +kernel

theorem checked1 : computedScore 0x1 < 0 := by
  rw [← sumChunks, value1_0, value1_1, value1_2]
  decide +kernel

end Erdos23Certificate112To116
