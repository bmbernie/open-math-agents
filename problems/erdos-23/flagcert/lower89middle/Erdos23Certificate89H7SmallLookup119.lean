import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle031
import Erdos23Certificate89H7SmallBundle023
import Erdos23Certificate89H7SmallChecked024
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle029
import Erdos23Certificate89H7SmallChecked047

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models119 : Array Nat := #[2123, 1050699, 139, 540811, 1065099, 34579, 263955]
private def witnesses119 : Array (Nat × Nat) := #[(2, 659955), (4, 748629), (3, 763035), (0, 769755), (1, 769797), (6, 800667), (6, 800667), (5, 800667)]
private theorem deletionOK119 : checkDeletionWords (h := 7) 0x1008713 models119 witnesses119 = true := by decide +kernel

private def lowerValues29_119 : Array Int := #[1207433914341362645620692240000, 614424346780339930730923843200, 582299853992409043255784342400, -546247199759115275116903468800, 1511856040446462533260162032000, 674621929831370734835557689600, 325178718279523299371892096000]

private theorem valuesOK29_119 (b : Fin models119.size) : lowerValues29_119[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models119[b.val]) := by
  fin_cases b
  · exact checked29_20.symm
  · exact checked29_23.symm
  · exact checked29_24.symm
  · exact checked29_31.symm
  · exact checked29_32.symm
  · exact checked29_45.symm
  · exact checked29_47.symm

theorem liftedValue29_119 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x1008713) = (4694746322191876211330000870400) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x1008713 models119 witnesses119 lowerValues29_119 deletionOK119 valuesOK29_119]
  decide +kernel

private def lowerValues37_119 : Array Int := #[-3479593897784324736403508505600, 4298072538106325925331469884800, 3802089674281500853555408473600, -12797968942759527176693670950400, -2042638031803489341105141734400, 6537982615882448370861870633600, -4220897224597142739457158489600]

private theorem valuesOK37_119 (b : Fin models119.size) : lowerValues37_119[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models119[b.val]) := by
  fin_cases b
  · exact checked37_20.symm
  · exact checked37_23.symm
  · exact checked37_24.symm
  · exact checked37_31.symm
  · exact checked37_32.symm
  · exact checked37_45.symm
  · exact checked37_47.symm

theorem liftedValue37_119 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x1008713) = (-12123850493271351583367889177600) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x1008713 models119 witnesses119 lowerValues37_119 deletionOK119 valuesOK37_119]
  decide +kernel

private def lowerValues48_119 : Array Int := #[-351967291824817980059998233600, -612882173850858915884289763200, 66837154013066557162593936000, -2405486790883135818046871020800, -1661306652117309767655460636800, 267243250658997863016899193600, 2011281538740326196841109289600]

private theorem valuesOK48_119 (b : Fin models119.size) : lowerValues48_119[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models119[b.val]) := by
  fin_cases b
  · exact checked48_20.symm
  · exact checked48_23.symm
  · exact checked48_24.symm
  · exact checked48_31.symm
  · exact checked48_32.symm
  · exact checked48_45.symm
  · exact checked48_47.symm

theorem liftedValue48_119 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x1008713) = (-674999426523405667784907945600) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x1008713 models119 witnesses119 lowerValues48_119 deletionOK119 valuesOK48_119]
  decide +kernel

private def lowerValues49_119 : Array Int := #[-230490187273820344182615072000, 1561708943983772788603180320000, -631789648196759066041196400000, -141062162741924619086004960000, -567457307525423266236519696000, 669765406396875832644578208000, 304404569030087604391176864000]

private theorem valuesOK49_119 (b : Fin models119.size) : lowerValues49_119[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models119[b.val]) := by
  fin_cases b
  · exact checked49_20.symm
  · exact checked49_23.symm
  · exact checked49_24.symm
  · exact checked49_31.symm
  · exact checked49_32.symm
  · exact checked49_45.symm
  · exact checked49_47.symm

theorem liftedValue49_119 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x1008713) = (1269484182702896534483776128000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x1008713 models119 witnesses119 lowerValues49_119 deletionOK119 valuesOK49_119]
  decide +kernel

private def lowerValues51_119 : Array Int := #[-461628994956636314078941824000, -658958954559633121302681696000, 481017585317646282192459849600, 904937806636961228831105683200, 49678217950167832442330390400, -973602175819259888379532454400, 333246150434043309953282284800]

private theorem valuesOK51_119 (b : Fin models119.size) : lowerValues51_119[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models119[b.val]) := by
  fin_cases b
  · exact checked51_20.symm
  · exact checked51_23.symm
  · exact checked51_24.symm
  · exact checked51_31.symm
  · exact checked51_32.symm
  · exact checked51_45.symm
  · exact checked51_47.symm

theorem liftedValue51_119 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x1008713) = (7935785437332639611304518400) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x1008713 models119 witnesses119 lowerValues51_119 deletionOK119 valuesOK51_119]
  decide +kernel

end Erdos23Certificate89H7Small
