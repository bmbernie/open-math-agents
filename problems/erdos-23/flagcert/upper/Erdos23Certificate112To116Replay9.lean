import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value18_0 : scoreChunk 0x113 0 = -12654055219921021272920093232 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value18_1 : scoreChunk 0x113 1 = -3731210230437930240000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue18_6 : refined6 0x113 = 2107885878148524054230924736 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue18_7 : refined7 0x113 = 20522942424402671920924983264 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue18_8 : refined8 0x113 = -6248271585312620039021423424 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value18_2 : scoreChunk 0x113 2 = 16382556717238575936134484576 := by
  rw [refined_eq, refinedValue18_6, refinedValue18_7, refinedValue18_8]
  decide +kernel

theorem checked18 : computedScore 0x113 < 0 := by
  rw [← sumChunks, value18_0, value18_1, value18_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value19_0 : scoreChunk 0x2113 0 = -35887185445312634638258077024 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value19_1 : scoreChunk 0x2113 1 = 4748135667550894080000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue19_6 : refined6 0x2113 = -4859366867308706702681601408 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue19_7 : refined7 0x2113 = 7792534362485383271430649056 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue19_8 : refined8 0x2113 = -4241435529817959770528519904 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value19_2 : scoreChunk 0x2113 2 = -1308268034641283201779472256 := by
  rw [refined_eq, refinedValue19_6, refinedValue19_7, refinedValue19_8]
  decide +kernel

theorem checked19 : computedScore 0x2113 < 0 := by
  rw [← sumChunks, value19_0, value19_1, value19_2]
  decide +kernel

end Erdos23Certificate112To116
