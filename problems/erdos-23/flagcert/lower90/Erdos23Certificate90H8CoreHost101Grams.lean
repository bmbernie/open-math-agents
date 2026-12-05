import Erdos23Certificate90H8CoreHost101GramsMemoPureB38B41B47B49B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreBoost49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm101 : Symmetric host101 := by
  have eq : host101 = Erdos23Enumeration.matrix 8 67330323 := Erdos23Certificate90H8.padded_eq 67330323 padding101 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number101_Grams0 : (treeFast38 host101 tags101_4 + 0) = 327638625694355302449245807282565120 := by
  rw [add_zero]
  exact ((treeFastOK38 host101 tags101_4).trans (boostFastOK38 host101 tags101_4).symm).trans halfNumber101_38

theorem number101_Grams1 : (treeFast41 host101 tags101_4 + 0) = -703973593656191436962696084162396160 := by
  rw [add_zero]
  exact ((treeFastOK41 host101 tags101_4).trans (boostFastOK41 host101 tags101_4).symm).trans halfNumber101_41

theorem number101_Grams2 : (symFast44 host101 tags101_2 + 0) = -1704428340858276014229273988300800 := by
  rw [add_zero]
  exact ((symFastOK44 host101 tags101_2).trans (quadFastOK44 host101 computedSymm101 tags101_2 tagOK101_2).symm).trans halfNumber101_44

theorem number101_Grams3 : (treeFast46 host101 tags101_4 + 0) = -1062225660693110334045746335413534720 := by
  rw [add_zero]
  exact ((treeFastOK46 host101 tags101_4).trans (halfFastOK46 host101 tags101_4).symm).trans halfNumber101_46

theorem number101_Grams4 : (treeFast47 host101 tags101_4 + 0) = 212420316736989439832331589049364480 := by
  rw [add_zero]
  exact ((treeFastOK47 host101 tags101_4).trans (boostFastOK47 host101 tags101_4).symm).trans halfNumber101_47

theorem number101_Grams5 : (symFast48 host101 tags101_3 + 0) = 54445625052854302734441509703168000 := by
  rw [add_zero]
  exact ((symFastOK48 host101 tags101_3).trans (quadFastOK48 host101 computedSymm101 tags101_3 tagOK101_3).symm).trans halfNumber101_48

theorem number101_Grams6 : (treeFast49 host101 tags101_4 + 0) = -28777201101715993210672676152381440 := by
  rw [add_zero]
  exact ((treeFastOK49 host101 tags101_4).trans (boostFastOK49 host101 tags101_4).symm).trans halfNumber101_49

theorem number101_Grams7 : (treeFast50 host101 tags101_4 + 0) = 571676157235274001720133262584504320 := by
  rw [add_zero]
  exact ((treeFastOK50 host101 tags101_4).trans (halfFastOK50 host101 tags101_4).symm).trans halfNumber101_50

theorem number101_Grams8 : (treeFast51 host101 tags101_4 + 0) = -36809219425171969460176457129472000 := by
  rw [add_zero]
  exact ((treeFastOK51 host101 tags101_4).trans (boostFastOK51 host101 tags101_4).symm).trans halfNumber101_51

theorem number101_Grams9 : (symFast53 host101 tags101_3 + 0) = 21946329251057883240079460451532800 := by
  rw [add_zero]
  exact ((symFastOK53 host101 tags101_3).trans (quadFastOK53 host101 computedSymm101 tags101_3 tagOK101_3).symm).trans halfNumber101_53

theorem number101_Grams10 : (symFast54 host101 tags101_3 + 0) = -170346270972069483873838270208409600 := by
  rw [add_zero]
  exact ((symFastOK54 host101 tags101_3).trans (quadFastOK54 host101 computedSymm101 tags101_3 tagOK101_3).symm).trans halfNumber101_54

end Erdos23Certificate90H8Core
