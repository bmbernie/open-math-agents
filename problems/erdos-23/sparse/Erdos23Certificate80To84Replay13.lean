import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value24_0 : score0 0x33 = (-140447379958218912967153920 : ℤ) := by
  decide +kernel

private theorem value24_1 : score1 0x33 = (0 : ℤ) := by
  decide +kernel

private theorem value24_2 : score2 0x33 = (0 : ℤ) := by
  decide +kernel

private theorem value24_3 : score3 0x33 = (778266244784437021426480128 : ℤ) := by
  decide +kernel

private theorem value24_4 : score4 0x33 = (-106695102757667392130131200 : ℤ) := by
  decide +kernel

private theorem value24_5 : score5 0x33 = (-23942251146824820604058880 : ℤ) := by
  decide +kernel

private theorem value24_6 : score6 0x33 = (-97327218831575040000000000 : ℤ) := by
  decide +kernel

private theorem value24_7 : score7 0x33 = (369121460378711040000000000 : ℤ) := by
  decide +kernel

private theorem value24_8 : score8 0x33 = (-594035595397021993248515328 : ℤ) := by
  decide +kernel

private theorem value24_9 : score9 0x33 = (-251827772558503680000000000 : ℤ) := by
  decide +kernel

private theorem value24_10 : score10 0x33 = (0 : ℤ) := by
  decide +kernel

private theorem value24_11 : score11 0x33 = (64178459579840931454985856 : ℤ) := by
  decide +kernel

theorem host24 : computedScore 0x33 < 0 := by
  unfold computedScore
  rw [value24_0, value24_1, value24_2, value24_3, value24_4, value24_5, value24_6, value24_7, value24_8, value24_9, value24_10, value24_11]; decide

private theorem value25_0 : score0 0x4033 = (-288692690929340685772055040 : ℤ) := by
  decide +kernel

private theorem value25_1 : score1 0x4033 = (-1915972671394455134570790912 : ℤ) := by
  decide +kernel

private theorem value25_2 : score2 0x4033 = (0 : ℤ) := by
  decide +kernel

private theorem value25_3 : score3 0x4033 = (295782868766840221426480128 : ℤ) := by
  decide +kernel

private theorem value25_4 : score4 0x4033 = (1127340872581165413571897728 : ℤ) := by
  decide +kernel

private theorem value25_5 : score5 0x4033 = (-23942251146824820604058880 : ℤ) := by
  decide +kernel

private theorem value25_6 : score6 0x4033 = (326872546264535040000000000 : ℤ) := by
  decide +kernel

private theorem value25_7 : score7 0x4033 = (931085222173223040000000000 : ℤ) := by
  decide +kernel

private theorem value25_8 : score8 0x4033 = (-606621843158688274631417088 : ℤ) := by
  decide +kernel

private theorem value25_9 : score9 0x4033 = (0 : ℤ) := by
  decide +kernel

private theorem value25_10 : score10 0x4033 = (0 : ℤ) := by
  decide +kernel

private theorem value25_11 : score11 0x4033 = (151450422559991882151080256 : ℤ) := by
  decide +kernel

theorem host25 : computedScore 0x4033 < 0 := by
  unfold computedScore
  rw [value25_0, value25_1, value25_2, value25_3, value25_4, value25_5, value25_6, value25_7, value25_8, value25_9, value25_10, value25_11]; decide

end Erdos23Certificate80To84
