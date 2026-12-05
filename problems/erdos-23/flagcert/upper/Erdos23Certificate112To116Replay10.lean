import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value20_0 : scoreChunk 0x6113 0 = -132666594884529464599618488480 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value20_1 : scoreChunk 0x6113 1 = -5611433061651056640000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue20_6 : refined6 0x6113 = 42994635846656626189494670464 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue20_7 : refined7 0x6113 = 97684475306334895639373372352 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue20_8 : refined8 0x6113 = -2403791650515831622926485760 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value20_2 : scoreChunk 0x6113 2 = 138275319502475690205941557056 := by
  rw [refined_eq, refinedValue20_6, refinedValue20_7, refinedValue20_8]
  decide +kernel

theorem checked20 : computedScore 0x6113 < 0 := by
  rw [← sumChunks, value20_0, value20_1, value20_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value21_0 : scoreChunk 0x313 0 = -29315217237102733915553245440 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value21_1 : scoreChunk 0x313 1 = -2787731168448441600000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue21_6 : refined6 0x313 = 4265497632402756742920459840 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue21_7 : refined7 0x313 = 35735355742763748411080183520 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue21_8 : refined8 0x313 = -7900618562354553167768143200 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value21_2 : scoreChunk 0x313 2 = 32100234812811951986232500160 := by
  rw [refined_eq, refinedValue21_6, refinedValue21_7, refinedValue21_8]
  decide +kernel

theorem checked21 : computedScore 0x313 < 0 := by
  rw [← sumChunks, value21_0, value21_1, value21_2]
  decide +kernel

end Erdos23Certificate112To116
