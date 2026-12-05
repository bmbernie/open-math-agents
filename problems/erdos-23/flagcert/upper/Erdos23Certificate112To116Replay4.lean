import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value8_0 : scoreChunk 0x3 0 = -20841791854752245323894147200 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value8_1 : scoreChunk 0x3 1 = 13633444210907062080000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue8_6 : refined6 0x3 = 423353899654725343729892544 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue8_7 : refined7 0x3 = 11696600518535536604802891936 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue8_8 : refined8 0x3 = -4914312721358161648723612416 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value8_2 : scoreChunk 0x3 2 = 7205641696832100299809172064 := by
  rw [refined_eq, refinedValue8_6, refinedValue8_7, refinedValue8_8]
  decide +kernel

theorem checked8 : computedScore 0x3 < 0 := by
  rw [← sumChunks, value8_0, value8_1, value8_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value9_0 : scoreChunk 0xb 0 = 7573958384256946709432963712 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value9_1 : scoreChunk 0xb 1 = -9312026902692433920000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue9_6 : refined6 0xb = -2646124611545336067035188992 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue9_7 : refined7 0xb = -6832179839530033610065278912 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue9_8 : refined8 0xb = 11213665266656589124445763552 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value9_2 : scoreChunk 0xb 2 = 1735360815581219447345295648 := by
  rw [refined_eq, refinedValue9_6, refinedValue9_7, refinedValue9_8]
  decide +kernel

theorem checked9 : computedScore 0xb < 0 := by
  rw [← sumChunks, value9_0, value9_1, value9_2]
  decide +kernel

end Erdos23Certificate112To116
