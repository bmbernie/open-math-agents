import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value4_0 : score0 0x61 = (-679764073046383175740132320 : ℤ) := by
  decide +kernel

private theorem value4_1 : score1 0x61 = (439100190918506941087032384 : ℤ) := by
  decide +kernel

private theorem value4_2 : score2 0x61 = (0 : ℤ) := by
  decide +kernel

private theorem value4_3 : score3 0x61 = (0 : ℤ) := by
  decide +kernel

private theorem value4_4 : score4 0x61 = (-343205807077886650914671424 : ℤ) := by
  decide +kernel

private theorem value4_5 : score5 0x61 = (945088861058874497528640 : ℤ) := by
  decide +kernel

private theorem value4_6 : score6 0x61 = (71618142159083520000000000 : ℤ) := by
  decide +kernel

private theorem value4_7 : score7 0x61 = (240165565566917760000000000 : ℤ) := by
  decide +kernel

private theorem value4_8 : score8 0x61 = (528150222743740794756791232 : ℤ) := by
  decide +kernel

private theorem value4_9 : score9 0x61 = (-337124276167029120000000000 : ℤ) := by
  decide +kernel

private theorem value4_10 : score10 0x61 = (0 : ℤ) := by
  decide +kernel

private theorem value4_11 : score11 0x61 = (77406915035817237380634432 : ℤ) := by
  decide +kernel

theorem host4 : computedScore 0x61 < 0 := by
  unfold computedScore
  rw [value4_0, value4_1, value4_2, value4_3, value4_4, value4_5, value4_6, value4_7, value4_8, value4_9, value4_10, value4_11]; decide

private theorem value5_0 : score0 0x461 = (-1073406602704719237604483680 : ℤ) := by
  decide +kernel

private theorem value5_1 : score1 0x461 = (527544327913393849071906816 : ℤ) := by
  decide +kernel

private theorem value5_2 : score2 0x461 = (810538317381703680000000000 : ℤ) := by
  decide +kernel

private theorem value5_3 : score3 0x461 = (0 : ℤ) := by
  decide +kernel

private theorem value5_4 : score4 0x461 = (-14846383076896756847556864 : ℤ) := by
  decide +kernel

private theorem value5_5 : score5 0x461 = (23627221526471862438216000 : ℤ) := by
  decide +kernel

private theorem value5_6 : score6 0x461 = (214854426477250560000000000 : ℤ) := by
  decide +kernel

private theorem value5_7 : score7 0x461 = (266193360850032000000000000 : ℤ) := by
  decide +kernel

private theorem value5_8 : score8 0x461 = (-616766649739869273773724288 : ℤ) := by
  decide +kernel

private theorem value5_9 : score9 0x461 = (-294476024362766400000000000 : ℤ) := by
  decide +kernel

private theorem value5_10 : score10 0x461 = (0 : ℤ) := by
  decide +kernel

private theorem value5_11 : score11 0x461 = (154023790186590973926409440 : ℤ) := by
  decide +kernel

theorem host5 : computedScore 0x461 < 0 := by
  unfold computedScore
  rw [value5_0, value5_1, value5_2, value5_3, value5_4, value5_5, value5_6, value5_7, value5_8, value5_9, value5_10, value5_11]; decide

end Erdos23Certificate80To84
