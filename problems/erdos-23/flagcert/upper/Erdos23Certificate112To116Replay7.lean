import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value14_0 : scoreChunk 0x88b 0 = -24299179419306646543077134592 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value14_1 : scoreChunk 0x88b 1 = 9415081120270129920000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue14_6 : refined6 0x88b = -57531217349717936217993600 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue14_7 : refined7 0x88b = 1662054921218452371671624256 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue14_8 : refined8 0x88b = 13276861834642849308471764928 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value14_2 : scoreChunk 0x88b 2 = 14881385538511583743925395584 := by
  rw [refined_eq, refinedValue14_6, refinedValue14_7, refinedValue14_8]
  decide +kernel

theorem checked14 : computedScore 0x88b < 0 := by
  rw [← sumChunks, value14_0, value14_1, value14_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value15_0 : scoreChunk 0x108b 0 = 29810816010433810486470613200 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value15_1 : scoreChunk 0x108b 1 = 3806784533743551360000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue15_6 : refined6 0x108b = -1939910092115541537858406848 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue15_7 : refined7 0x108b = -30703406976495642270765309888 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue15_8 : refined8 0x108b = -976993440510136643989991904 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value15_2 : scoreChunk 0x108b 2 = -33620310509121320452613708640 := by
  rw [refined_eq, refinedValue15_6, refinedValue15_7, refinedValue15_8]
  decide +kernel

theorem checked15 : computedScore 0x108b < 0 := by
  rw [← sumChunks, value15_0, value15_1, value15_2]
  decide +kernel

end Erdos23Certificate112To116
