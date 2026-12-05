import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value24_0 : scoreChunk 0x33 0 = 14509530312354523686773761536 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value24_1 : scoreChunk 0x33 1 = -3721465086441822720000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue24_6 : refined6 0x33 = 4702944849759660948498759936 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue24_7 : refined7 0x33 = -9347074799748752284461448128 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue24_8 : refined8 0x33 = -6146646002188520588897609472 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value24_2 : scoreChunk 0x33 2 = -10790775952177611924860297664 := by
  rw [refined_eq, refinedValue24_6, refinedValue24_7, refinedValue24_8]
  decide +kernel

theorem checked24 : computedScore 0x33 < 0 := by
  rw [← sumChunks, value24_0, value24_1, value24_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value25_0 : scoreChunk 0x4033 0 = 107035660620945132397972594944 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value25_1 : scoreChunk 0x4033 1 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue25_6 : refined6 0x4033 = -8173645928934561727437730560 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue25_7 : refined7 0x4033 = -94651463413049722319892259200 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue25_8 : refined8 0x4033 = -4213265894006312283617799168 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value25_2 : scoreChunk 0x4033 2 = -107038375235990596330947788928 := by
  rw [refined_eq, refinedValue25_6, refinedValue25_7, refinedValue25_8]
  decide +kernel

theorem checked25 : computedScore 0x4033 < 0 := by
  rw [← sumChunks, value25_0, value25_1, value25_2]
  decide +kernel

end Erdos23Certificate112To116
