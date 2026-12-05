import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value4_0 : scoreChunk 0x61 0 = -32868324529385614066545464640 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value4_1 : scoreChunk 0x61 1 = -2594290565067616800000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue4_6 : refined6 0x61 = -10203251614954687109029440 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue4_7 : refined7 0x61 = 37502214712308762591432911808 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue4_8 : refined8 0x61 = -2032103202317971494963695136 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value4_2 : scoreChunk 0x61 2 = 35459908258375836409360187232 := by
  rw [refined_eq, refinedValue4_6, refinedValue4_7, refinedValue4_8]
  decide +kernel

theorem checked4 : computedScore 0x61 < 0 := by
  rw [← sumChunks, value4_0, value4_1, value4_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value5_0 : scoreChunk 0x461 0 = -9226774979716149447387098688 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value5_1 : scoreChunk 0x461 1 = -2535097859984178720000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue5_6 : refined6 0x461 = 4447661257268908539875030016 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue5_7 : refined7 0x461 = 488055936101382191649328992 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue5_8 : refined8 0x461 = 6823446238186576088543449920 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value5_2 : scoreChunk 0x461 2 = 11759163431556866820067808928 := by
  rw [refined_eq, refinedValue5_6, refinedValue5_7, refinedValue5_8]
  decide +kernel

theorem checked5 : computedScore 0x461 < 0 := by
  rw [← sumChunks, value5_0, value5_1, value5_2]
  decide +kernel

end Erdos23Certificate112To116
