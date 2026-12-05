import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value12_0 : scoreChunk 0x84b 0 = -1084747400045605191304354176 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value12_1 : scoreChunk 0x84b 1 = -1605280701409086240000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue12_6 : refined6 0x84b = 3922275119362463786596359840 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue12_7 : refined7 0x84b = 3287596389806757673078289856 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue12_8 : refined8 0x84b = -4522555981879165678891544640 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value12_2 : scoreChunk 0x84b 2 = 2687315527290055780783105056 := by
  rw [refined_eq, refinedValue12_6, refinedValue12_7, refinedValue12_8]
  decide +kernel

theorem checked12 : computedScore 0x84b < 0 := by
  rw [← sumChunks, value12_0, value12_1, value12_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value13_0 : scoreChunk 0x8b 0 = 72083258645387960632983552 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value13_1 : scoreChunk 0x8b 1 = -714758086097304480000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue13_6 : refined6 0x8b = 1361499544505527617109188192 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue13_7 : refined7 0x8b = -4880966270012385002603800416 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue13_8 : refined8 0x8b = 4159430613561137960506758528 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value13_2 : scoreChunk 0x8b 2 = 639963888054280575012146304 := by
  rw [refined_eq, refinedValue13_6, refinedValue13_7, refinedValue13_8]
  decide +kernel

theorem checked13 : computedScore 0x8b < 0 := by
  rw [← sumChunks, value13_0, value13_1, value13_2]
  decide +kernel

end Erdos23Certificate112To116
