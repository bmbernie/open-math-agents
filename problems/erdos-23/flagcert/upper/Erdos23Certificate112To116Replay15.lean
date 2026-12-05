import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value30_0 : scoreChunk 0x4073 0 = 44860745304896320013742032736 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value30_1 : scoreChunk 0x4073 1 = -3748193612827392960000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue30_6 : refined6 0x4073 = 13329532211145112971195737088 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue30_7 : refined7 0x4073 = -48943530772934269880503477536 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue30_8 : refined8 0x4073 = -5501265931361002132067744160 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value30_2 : scoreChunk 0x4073 2 = -41115264493150159041375484608 := by
  rw [refined_eq, refinedValue30_6, refinedValue30_7, refinedValue30_8]
  decide +kernel

theorem checked30 : computedScore 0x4073 < 0 := by
  rw [← sumChunks, value30_0, value30_1, value30_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value31_0 : scoreChunk 0x4873 0 = 26822913455918941773460503840 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value31_1 : scoreChunk 0x4873 1 = -5628161434826810880000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue31_6 : refined6 0x4873 = 651092451747726977643768960 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue31_7 : refined7 0x4873 = -21086986141496968470775107264 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue31_8 : refined8 0x4873 = -761570363062368175246835520 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value31_2 : scoreChunk 0x4873 2 = -21197464052811609668378173824 := by
  rw [refined_eq, refinedValue31_6, refinedValue31_7, refinedValue31_8]
  decide +kernel

theorem checked31 : computedScore 0x4873 < 0 := by
  rw [← sumChunks, value31_0, value31_1, value31_2]
  decide +kernel

end Erdos23Certificate112To116
