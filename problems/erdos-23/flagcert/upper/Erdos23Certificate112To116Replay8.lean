import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value16_0 : scoreChunk 0x408b 0 = -13101719397353804386474425120 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value16_1 : scoreChunk 0x408b 1 = -4651168348549356480000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue16_6 : refined6 0x408b = -1915123970483626788221515872 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue16_7 : refined7 0x408b = 15347134379770173872298732864 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue16_8 : refined8 0x408b = 4318168179421666752133178304 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value16_2 : scoreChunk 0x408b 2 = 17750178588708213836210395296 := by
  rw [refined_eq, refinedValue16_6, refinedValue16_7, refinedValue16_8]
  decide +kernel

theorem checked16 : computedScore 0x408b < 0 := by
  rw [← sumChunks, value16_0, value16_1, value16_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value17_0 : scoreChunk 0x13 0 = 6251293494311772986564136960 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value17_1 : scoreChunk 0x13 1 = 3251409378638541120000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue17_6 : refined6 0x13 = -1059949630903883677423834368 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue17_7 : refined7 0x13 = -1775011436173995248205146016 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue17_8 : refined8 0x13 = -6670450352821813387984662816 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value17_2 : scoreChunk 0x13 2 = -9505411419899692313613643200 := by
  rw [refined_eq, refinedValue17_6, refinedValue17_7, refinedValue17_8]
  decide +kernel

theorem checked17 : computedScore 0x13 < 0 := by
  rw [← sumChunks, value17_0, value17_1, value17_2]
  decide +kernel

end Erdos23Certificate112To116
