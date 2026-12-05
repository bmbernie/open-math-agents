import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value10_0 : score0 0x4b = (0 : ℤ) := by
  decide +kernel

private theorem value10_1 : score1 0x4b = (0 : ℤ) := by
  decide +kernel

private theorem value10_2 : score2 0x4b = (852465658473031680000000000 : ℤ) := by
  decide +kernel

private theorem value10_3 : score3 0x4b = (0 : ℤ) := by
  decide +kernel

private theorem value10_4 : score4 0x4b = (149297852998486391839428096 : ℤ) := by
  decide +kernel

private theorem value10_5 : score5 0x4b = (88838352939534202767692160 : ℤ) := by
  decide +kernel

private theorem value10_6 : score6 0x4b = (-206590794689664000000000000 : ℤ) := by
  decide +kernel

private theorem value10_7 : score7 0x4b = (-88731120283344000000000000 : ℤ) := by
  decide +kernel

private theorem value10_8 : score8 0x4b = (-8438017051046211119568000 : ℤ) := by
  decide +kernel

private theorem value10_9 : score9 0x4b = (-714865935004784640000000000 : ℤ) := by
  decide +kernel

private theorem value10_10 : score10 0x4b = (0 : ℤ) := by
  decide +kernel

private theorem value10_11 : score11 0x4b = (-74685312376341015363227136 : ℤ) := by
  decide +kernel

theorem host10 : computedScore 0x4b < 0 := by
  unfold computedScore
  rw [value10_0, value10_1, value10_2, value10_3, value10_4, value10_5, value10_6, value10_7, value10_8, value10_9, value10_10, value10_11]; decide

private theorem value11_0 : score0 0x44b = (0 : ℤ) := by
  decide +kernel

private theorem value11_1 : score1 0x44b = (0 : ℤ) := by
  decide +kernel

private theorem value11_2 : score2 0x44b = (1483722752064537600000000000 : ℤ) := by
  decide +kernel

private theorem value11_3 : score3 0x44b = (0 : ℤ) := by
  decide +kernel

private theorem value11_4 : score4 0x44b = (-934527240677643881719207680 : ℤ) := by
  decide +kernel

private theorem value11_5 : score5 0x44b = (217370438043541134431587200 : ℤ) := by
  decide +kernel

private theorem value11_6 : score6 0x44b = (-344317991149440000000000000 : ℤ) := by
  decide +kernel

private theorem value11_7 : score7 0x44b = (0 : ℤ) := by
  decide +kernel

private theorem value11_8 : score8 0x44b = (0 : ℤ) := by
  decide +kernel

private theorem value11_9 : score9 0x44b = (-629569431396259200000000000 : ℤ) := by
  decide +kernel

private theorem value11_10 : score10 0x44b = (0 : ℤ) := by
  decide +kernel

private theorem value11_11 : score11 0x44b = (204614801075802059475603840 : ℤ) := by
  decide +kernel

theorem host11 : computedScore 0x44b < 0 := by
  unfold computedScore
  rw [value11_0, value11_1, value11_2, value11_3, value11_4, value11_5, value11_6, value11_7, value11_8, value11_9, value11_10, value11_11]; decide

end Erdos23Certificate80To84
