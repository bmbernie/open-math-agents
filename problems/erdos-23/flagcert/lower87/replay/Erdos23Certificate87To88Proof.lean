import Erdos23Certificate87To88Criterion
import Erdos23Certificate87To88CheckedWindow000
import Erdos23Certificate87To88CheckedWindow020
import Erdos23Certificate87To88CheckedWindow040
import Erdos23Certificate87To88CheckedWindow060
import Erdos23Certificate87To88CheckedWindow080
import Erdos23Certificate87To88CheckedWindow100
import Erdos23Certificate87To88CheckedWindow120
import Erdos23Certificate87To88CheckedWindow140
import Erdos23Certificate87To88CheckedWindow160
import Erdos23Certificate87To88CheckedWindow180
import Erdos23Certificate87To88CheckedWindow200
import Erdos23Certificate87To88CheckedWindow220
import Erdos23Certificate87To88CheckedWindow240
import Erdos23Certificate87To88CheckedWindow260
import Erdos23Certificate87To88CheckedWindow280
import Erdos23Certificate87To88CheckedWindow300
import Erdos23Certificate87To88CheckedWindow320
import Erdos23Certificate87To88CheckedWindow340
import Erdos23Certificate87To88CheckedWindow360
import Erdos23Certificate87To88CheckedWindow380
import Erdos23Certificate87To88CheckedWindow400

namespace Erdos23Certificate87To88
open Erdos23Enumeration FlagHosts8

set_option maxHeartbeats 0
set_option maxRecDepth 12000

private theorem checked (i : Fin masks8.size) : computedScore (masks8[i.val]'i.isLt) < 0 := by
  have hi : i.val < 410 := i.isLt
  by_cases h : i.val < 20
  · exact checkedWindow000 i (by omega) h
  by_cases h : i.val < 40
  · exact checkedWindow020 i (by omega) h
  by_cases h : i.val < 60
  · exact checkedWindow040 i (by omega) h
  by_cases h : i.val < 80
  · exact checkedWindow060 i (by omega) h
  by_cases h : i.val < 100
  · exact checkedWindow080 i (by omega) h
  by_cases h : i.val < 120
  · exact checkedWindow100 i (by omega) h
  by_cases h : i.val < 140
  · exact checkedWindow120 i (by omega) h
  by_cases h : i.val < 160
  · exact checkedWindow140 i (by omega) h
  by_cases h : i.val < 180
  · exact checkedWindow160 i (by omega) h
  by_cases h : i.val < 200
  · exact checkedWindow180 i (by omega) h
  by_cases h : i.val < 220
  · exact checkedWindow200 i (by omega) h
  by_cases h : i.val < 240
  · exact checkedWindow220 i (by omega) h
  by_cases h : i.val < 260
  · exact checkedWindow240 i (by omega) h
  by_cases h : i.val < 280
  · exact checkedWindow260 i (by omega) h
  by_cases h : i.val < 300
  · exact checkedWindow280 i (by omega) h
  by_cases h : i.val < 320
  · exact checkedWindow300 i (by omega) h
  by_cases h : i.val < 340
  · exact checkedWindow320 i (by omega) h
  by_cases h : i.val < 360
  · exact checkedWindow340 i (by omega) h
  by_cases h : i.val < 380
  · exact checkedWindow360 i (by omega) h
  by_cases h : i.val < 400
  · exact checkedWindow380 i (by omega) h
  exact checkedWindow400 i (by omega) hi

theorem eliminates {A : AdjMatrix 25} (bad : CutObstruction 25 87 88 A) : False := by
  exact eliminates_of_host_checks checked bad

#print axioms eliminates

end Erdos23Certificate87To88
