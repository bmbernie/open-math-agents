import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value34_0 : scoreChunk 0x9b3 0 = -2877581272521795840000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value34_1 : scoreChunk 0x9b3 1 = -4708270006985825280000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue34_6 : refined6 0x9b3 = -361247643782334102282328224 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue34_7 : refined7 0x9b3 = 16703880506442568269410203008 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue34_8 : refined8 0x9b3 = -8759490897692399424150951360 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value34_2 : scoreChunk 0x9b3 2 = 7583141964967834742976923424 := by
  rw [refined_eq, refinedValue34_6, refinedValue34_7, refinedValue34_8]
  decide +kernel

theorem checked34 : computedScore 0x9b3 < 0 := by
  rw [← sumChunks, value34_0, value34_1, value34_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value35_0 : scoreChunk 0x19b3 0 = -5755162545043591680000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value35_1 : scoreChunk 0x19b3 1 = -1927646035923928320000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue35_6 : refined6 0x19b3 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue35_7 : refined7 0x19b3 = 25894412710116896100191895936 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue35_8 : refined8 0x19b3 = -18214312671040604679648299520 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value35_2 : scoreChunk 0x19b3 2 = 7680100039076291420543596416 := by
  rw [refined_eq, refinedValue35_6, refinedValue35_7, refinedValue35_8]
  decide +kernel

theorem checked35 : computedScore 0x19b3 < 0 := by
  rw [← sumChunks, value35_0, value35_1, value35_2]
  decide +kernel

end Erdos23Certificate112To116
