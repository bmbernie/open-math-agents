import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value22_0 : scoreChunk 0x713 0 = -10699149082127144058811399008 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value22_1 : scoreChunk 0x713 1 = 10465902214778989440000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue22_6 : refined6 0x713 = -7554792394446434409920864832 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue22_7 : refined7 0x713 = 8639477352703345631100326016 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue22_8 : refined8 0x713 = -854146389422011066531550400 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value22_2 : scoreChunk 0x713 2 = 230538568834900154647910784 := by
  rw [refined_eq, refinedValue22_6, refinedValue22_7, refinedValue22_8]
  decide +kernel

theorem checked22 : computedScore 0x713 < 0 := by
  rw [← sumChunks, value22_0, value22_1, value22_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value23_0 : scoreChunk 0x1b13 0 = 6615044477452637925562913280 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value23_1 : scoreChunk 0x1b13 1 = 10543080282239514240000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue23_6 : refined6 0x1b13 = -201538720687087415880834432 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue23_7 : refined7 0x1b13 = -14154509289042991246121938656 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue23_8 : refined8 0x1b13 = -2804785371511045417047958944 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value23_2 : scoreChunk 0x1b13 2 = -17160833381241124079050732032 := by
  rw [refined_eq, refinedValue23_6, refinedValue23_7, refinedValue23_8]
  decide +kernel

theorem checked23 : computedScore 0x1b13 < 0 := by
  rw [← sumChunks, value23_0, value23_1, value23_2]
  decide +kernel

end Erdos23Certificate112To116
