import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value2_0 : scoreChunk 0x21 0 = -15942909000344986886394803712 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value2_1 : scoreChunk 0x21 1 = -2934232087386821760000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue2_6 : refined6 0x21 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue2_7 : refined7 0x21 = 6368797755247569570513816000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue2_8 : refined8 0x21 = 12505636645736178118796766144 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value2_2 : scoreChunk 0x21 2 = 18874434400983747689310582144 := by
  rw [refined_eq, refinedValue2_6, refinedValue2_7, refinedValue2_8]
  decide +kernel

theorem checked2 : computedScore 0x21 < 0 := by
  rw [← sumChunks, value2_0, value2_1, value2_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value3_0 : scoreChunk 0x4021 0 = 223699512919858894669364038656 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value3_1 : scoreChunk 0x4021 1 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue3_6 : refined6 0x4021 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue3_7 : refined7 0x4021 = -247022188318244987841721562496 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue3_8 : refined8 0x4021 = 23319967157160086037183273792 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value3_2 : scoreChunk 0x4021 2 = -223702221161084901804538288704 := by
  rw [refined_eq, refinedValue3_6, refinedValue3_7, refinedValue3_8]
  decide +kernel

theorem checked3 : computedScore 0x4021 < 0 := by
  rw [← sumChunks, value3_0, value3_1, value3_2]
  decide +kernel

end Erdos23Certificate112To116
