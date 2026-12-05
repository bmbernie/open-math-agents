import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value16_0 : score0 0x408b = (448901168279345815403129760 : ℤ) := by
  decide +kernel

private theorem value16_1 : score1 0x408b = (258335308601880441306853632 : ℤ) := by
  decide +kernel

private theorem value16_2 : score2 0x408b = (-918135566872634880000000000 : ℤ) := by
  decide +kernel

private theorem value16_3 : score3 0x408b = (0 : ℤ) := by
  decide +kernel

private theorem value16_4 : score4 0x408b = (-175378255462221811406358336 : ℤ) := by
  decide +kernel

private theorem value16_5 : score5 0x408b = (4725444305294372487643200 : ℤ) := by
  decide +kernel

private theorem value16_6 : score6 0x408b = (145990828247362560000000000 : ℤ) := by
  decide +kernel

private theorem value16_7 : score7 0x408b = (-33126284905781760000000000 : ℤ) := by
  decide +kernel

private theorem value16_8 : score8 0x408b = (386741055263987876267079264 : ℤ) := by
  decide +kernel

private theorem value16_9 : score9 0x408b = (-104589760377120480000000000 : ℤ) := by
  decide +kernel

private theorem value16_10 : score10 0x408b = (35918965492319268674263872 : ℤ) := by
  decide +kernel

private theorem value16_11 : score11 0x408b = (-52096863890225771319735648 : ℤ) := by
  decide +kernel

theorem host16 : computedScore 0x408b < 0 := by
  unfold computedScore
  rw [value16_0, value16_1, value16_2, value16_3, value16_4, value16_5, value16_6, value16_7, value16_8, value16_9, value16_10, value16_11]; decide

private theorem value17_0 : score0 0x13 = (61267862575910705974015680 : ℤ) := by
  decide +kernel

private theorem value17_1 : score1 0x13 = (0 : ℤ) := by
  decide +kernel

private theorem value17_2 : score2 0x13 = (0 : ℤ) := by
  decide +kernel

private theorem value17_3 : score3 0x13 = (0 : ℤ) := by
  decide +kernel

private theorem value17_4 : score4 0x13 = (205458287489883159416967744 : ℤ) := by
  decide +kernel

private theorem value17_5 : score5 0x13 = (-5040473925647330653486080 : ℤ) := by
  decide +kernel

private theorem value17_6 : score6 0x13 = (-68863598229888000000000000 : ℤ) := by
  decide +kernel

private theorem value17_7 : score7 0x13 = (-177462240566688000000000000 : ℤ) := by
  decide +kernel

private theorem value17_8 : score8 0x13 = (-339025837274617590756460032 : ℤ) := by
  decide +kernel

private theorem value17_9 : score9 0x13 = (304630370030448000000000000 : ℤ) := by
  decide +kernel

private theorem value17_10 : score10 0x13 = (13080453942778129125497664 : ℤ) := by
  decide +kernel

private theorem value17_11 : score11 0x13 = (3243874280999251350195360 : ℤ) := by
  decide +kernel

theorem host17 : computedScore 0x13 < 0 := by
  unfold computedScore
  rw [value17_0, value17_1, value17_2, value17_3, value17_4, value17_5, value17_6, value17_7, value17_8, value17_9, value17_10, value17_11]; decide

end Erdos23Certificate80To84
