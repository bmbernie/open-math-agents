import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value26_0 : scoreChunk 0x73 0 = 3019482074332665236899029888 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value26_1 : scoreChunk 0x73 1 = -3739574417025807360000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue26_6 : refined6 0x73 = -1776557333886089592742226784 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue26_7 : refined7 0x73 = 2934529486501658956205160096 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue26_8 : refined8 0x73 = -440589735378479645099514912 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value26_2 : scoreChunk 0x73 2 = 717382417237089718363418400 := by
  rw [refined_eq, refinedValue26_6, refinedValue26_7, refinedValue26_8]
  decide +kernel

theorem checked26 : computedScore 0x73 < 0 := by
  rw [← sumChunks, value26_0, value26_1, value26_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value27_0 : scoreChunk 0x473 0 = 8359537273103973690386911104 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value27_1 : scoreChunk 0x473 1 = -5587854839836536960000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue27_6 : refined6 0x473 = 1153940395942375295475942336 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue27_7 : refined7 0x473 = 2572011482809540241105054496 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue27_8 : refined8 0x473 = -6500346828486662655891503424 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value27_2 : scoreChunk 0x473 2 = -2774394949734747119310506592 := by
  rw [refined_eq, refinedValue27_6, refinedValue27_7, refinedValue27_8]
  decide +kernel

theorem checked27 : computedScore 0x473 < 0 := by
  rw [← sumChunks, value27_0, value27_1, value27_2]
  decide +kernel

end Erdos23Certificate112To116
