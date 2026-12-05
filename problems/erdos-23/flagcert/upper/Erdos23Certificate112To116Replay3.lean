import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value6_0 : scoreChunk 0x861 0 = 26222865348616683118608327168 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value6_1 : scoreChunk 0x861 1 = 6618613354767912960000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue6_6 : refined6 0x861 = 1760144878180146759919183104 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue6_7 : refined7 0x861 = -83489307146186082543378234720 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue6_8 : refined8 0x861 = -2313614877198431056985713440 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value6_2 : scoreChunk 0x861 2 = -84042777145204366840444765056 := by
  rw [refined_eq, refinedValue6_6, refinedValue6_7, refinedValue6_8]
  decide +kernel

theorem checked6 : computedScore 0x861 < 0 := by
  rw [← sumChunks, value6_0, value6_1, value6_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value7_0 : scoreChunk 0x1061 0 = -125071865149069252400789096448 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value7_1 : scoreChunk 0x1061 1 = -1860732543220911360000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue7_6 : refined6 0x1061 = -113561583512257124640832128 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue7_7 : refined7 0x1061 = 127058695952279458490336165568 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue7_8 : refined8 0x1061 = -15241028652138038496582528 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value7_2 : scoreChunk 0x1061 2 = 126929893340115063327198750912 := by
  rw [refined_eq, refinedValue7_6, refinedValue7_7, refinedValue7_8]
  decide +kernel

theorem checked7 : computedScore 0x1061 < 0 := by
  rw [← sumChunks, value7_0, value7_1, value7_2]
  decide +kernel

end Erdos23Certificate112To116
