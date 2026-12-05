import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value32_0 : scoreChunk 0x1b3 0 = -2877581272521795840000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value32_1 : scoreChunk 0x1b3 1 = -1877460916396665600000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue32_6 : refined6 0x1b3 = -3002330654314202113934834880 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue32_7 : refined7 0x1b3 = 10047474895260311691070531104 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue32_8 : refined8 0x1b3 = -2292810383615148370597909824 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value32_2 : scoreChunk 0x1b3 2 = 4752333857330961206537786400 := by
  rw [refined_eq, refinedValue32_6, refinedValue32_7, refinedValue32_8]
  decide +kernel

theorem checked32 : computedScore 0x1b3 < 0 := by
  rw [← sumChunks, value32_0, value32_1, value32_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value33_0 : scoreChunk 0x5b3 0 = 6133118843610704341990218240 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value33_1 : scoreChunk 0x5b3 1 = -3763796037808625280000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue33_6 : refined6 0x5b3 = -3021810047039248597142693760 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue33_7 : refined7 0x5b3 = -4066292970969654704920546752 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue33_8 : refined8 0x5b3 = 4716070592243243352382985568 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value33_2 : scoreChunk 0x5b3 2 = -2372032425765659949680254944 := by
  rw [refined_eq, refinedValue33_6, refinedValue33_7, refinedValue33_8]
  decide +kernel

theorem checked33 : computedScore 0x5b3 < 0 := by
  rw [← sumChunks, value33_0, value33_1, value33_2]
  decide +kernel

end Erdos23Certificate112To116
