import Erdos23Certificate89H7SmallPromoteSubset
import Erdos23Certificate89H8AcceleratedScoreFusedHybrid
import Erdos23Certificate89H7SmallBundle036
import Erdos23Certificate89H7SmallBundle042
import Erdos23Certificate89H7SmallBundle043

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

private def models114 : Array Nat := #[133217, 787, 1049363]
private def witnesses114 : Array (Nat × Nat) := #[(0, 724635), (0, 741441), (0, 758241), (0, 760641), (0, 763035), (1, 800667), (2, 800667), (2, 800667)]
private theorem deletionOK114 : checkDeletionWords (h := 7) 0x4100313 models114 witnesses114 = true := by decide +kernel

private def lowerValues29_114 : Array Int := #[85170087107672567488363814400, -2555102613230177024650914432000, -2555102613230177024650914432000]

private theorem valuesOK29_114 (b : Fin models114.size) : lowerValues29_114[b.val]?.getD 0 =
    certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models114[b.val]) := by
  fin_cases b
  · exact checked29_11.symm
  · exact checked29_42.symm
  · exact checked29_43.symm

theorem liftedValue29_114 : Erdos23Certificate89H8.block13 (Erdos23Enumeration.matrix 8 0x4100313) = (-7239457404152168236510924224000) := by
  unfold Erdos23Certificate89H8.block13
  rw [promoteSubset29 0x4100313 models114 witnesses114 lowerValues29_114 deletionOK114 valuesOK29_114]
  decide +kernel

private def lowerValues37_114 : Array Int := #[2796734026247208897002277801600, 1587288663038814500299594752000, -5996671359567949331270944560000]

private theorem valuesOK37_114 (b : Fin models114.size) : lowerValues37_114[b.val]?.getD 0 =
    certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models114[b.val]) := by
  fin_cases b
  · exact checked37_11.symm
  · exact checked37_42.symm
  · exact checked37_43.symm

theorem liftedValue37_114 : Erdos23Certificate89H8.block17 (Erdos23Enumeration.matrix 8 0x4100313) = (3577616075138960322769094640000) := by
  unfold Erdos23Certificate89H8.block17
  rw [promoteSubset37 0x4100313 models114 witnesses114 lowerValues37_114 deletionOK114 valuesOK37_114]
  decide +kernel

private def lowerValues48_114 : Array Int := #[60636268888534370129660284800, 239265112443595010756960592000, -304107701451196761439179936000]

private theorem valuesOK48_114 (b : Fin models114.size) : lowerValues48_114[b.val]?.getD 0 =
    certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models114[b.val]) := by
  fin_cases b
  · exact checked48_11.symm
  · exact checked48_42.symm
  · exact checked48_43.symm

theorem liftedValue48_114 : Erdos23Certificate89H8.block21 (Erdos23Enumeration.matrix 8 0x4100313) = (-65768946016126661473097856000) := by
  unfold Erdos23Certificate89H8.block21
  rw [promoteSubset48 0x4100313 models114 witnesses114 lowerValues48_114 deletionOK114 valuesOK48_114]
  decide +kernel

private def lowerValues49_114 : Array Int := #[-94627861314955948089522720000, 1508195689494108552928599840000, 815712715530995008499609760000]

private theorem valuesOK49_114 (b : Fin models114.size) : lowerValues49_114[b.val]?.getD 0 =
    certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models114[b.val]) := by
  fin_cases b
  · exact checked49_11.symm
  · exact checked49_42.symm
  · exact checked49_43.symm

theorem liftedValue49_114 : Erdos23Certificate89H8.block22 (Erdos23Enumeration.matrix 8 0x4100313) = (2666481813981318829480205760000) := by
  unfold Erdos23Certificate89H8.block22
  rw [promoteSubset49 0x4100313 models114 witnesses114 lowerValues49_114 deletionOK114 valuesOK49_114]
  decide +kernel

private def lowerValues51_114 : Array Int := #[-101734937712938604284467488000, -1064167782133998570831101376000, -1064167782133998570831101376000]

private theorem valuesOK51_114 (b : Fin models114.size) : lowerValues51_114[b.val]?.getD 0 =
    certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models114[b.val]) := by
  fin_cases b
  · exact checked51_11.symm
  · exact checked51_42.symm
  · exact checked51_43.symm

theorem liftedValue51_114 : Erdos23Certificate89H8.block24 (Erdos23Enumeration.matrix 8 0x4100313) = (-3701178034966688733915641568000) := by
  unfold Erdos23Certificate89H8.block24
  rw [promoteSubset51 0x4100313 models114 witnesses114 lowerValues51_114 deletionOK114 valuesOK51_114]
  decide +kernel

end Erdos23Certificate89H7Small
