import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value36_0 : scoreChunk 0x25b3 0 = -4795968787536326400000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value36_1 : scoreChunk 0x25b3 1 = -3774412120785546240000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue36_6 : refined6 0x25b3 = 122862762338046967231978752 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue36_7 : refined7 0x25b3 = -385809842328517093564167552 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue36_8 : refined8 0x25b3 = 8830618239773844603335947008 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value36_2 : scoreChunk 0x25b3 2 = 8567671159783374477003758208 := by
  rw [refined_eq, refinedValue36_6, refinedValue36_7, refinedValue36_8]
  decide +kernel

theorem checked36 : computedScore 0x25b3 < 0 := by
  rw [← sumChunks, value36_0, value36_1, value36_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value37_0 : scoreChunk 0x65b3 0 = -8632743817565387520000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value37_1 : scoreChunk 0x65b3 1 = -50185119527262720000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue37_6 : refined6 0x65b3 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue37_7 : refined7 0x65b3 = -15359004639675666118785347712 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue37_8 : refined8 0x65b3 = 24039224802806296031213880384 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value37_2 : scoreChunk 0x65b3 2 = 8680220163130629912428532672 := by
  rw [refined_eq, refinedValue37_6, refinedValue37_7, refinedValue37_8]
  decide +kernel

theorem checked37 : computedScore 0x65b3 < 0 := by
  rw [← sumChunks, value37_0, value37_1, value37_2]
  decide +kernel

end Erdos23Certificate112To116
