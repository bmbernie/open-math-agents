import Erdos23Certificate90H8CoreHost314GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm314 : Symmetric host314 := by
  have eq : host314 = Erdos23Enumeration.matrix 8 135267763 := Erdos23Certificate90H8.padded_eq 135267763 padding314 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number314_Grams0 : (treeFast38 host314 tags314_4 + 0) = -171340640861495962697979679757905920 := by
  rw [add_zero]
  exact ((treeFastOK38 host314 tags314_4).trans (boostFastOK38 host314 tags314_4).symm).trans halfNumber314_38

theorem number314_Grams1 : (treeFast41 host314 tags314_4 + 0) = 342188867023056241247721246293237760 := by
  rw [add_zero]
  exact ((treeFastOK41 host314 tags314_4).trans (boostFastOK41 host314 tags314_4).symm).trans halfNumber314_41

theorem number314_Grams2 : (symFast44 host314 tags314_2 + 0) = -11192741246537629669123463739801600 := by
  rw [add_zero]
  exact ((symFastOK44 host314 tags314_2).trans (quadFastOK44 host314 computedSymm314 tags314_2 tagOK314_2).symm).trans halfNumber314_44

theorem number314_Grams3 : (treeFast46 host314 tags314_4 + 0) = 991004665920107334969032937177292800 := by
  rw [add_zero]
  exact ((treeFastOK46 host314 tags314_4).trans (halfFastOK46 host314 tags314_4).symm).trans halfNumber314_46

theorem number314_Grams4 : (treeFast47 host314 tags314_4 + 0) = 213613785721099389181189941661347840 := by
  rw [add_zero]
  exact ((treeFastOK47 host314 tags314_4).trans (boostFastOK47 host314 tags314_4).symm).trans halfNumber314_47

theorem number314_Grams5 : (symFast48 host314 tags314_3 + 0) = 33994871329604291377172185687603200 := by
  rw [add_zero]
  exact ((symFastOK48 host314 tags314_3).trans (quadFastOK48 host314 computedSymm314 tags314_3 tagOK314_3).symm).trans halfNumber314_48

theorem number314_Grams6 : (treeFast49 host314 tags314_4 + 0) = 352931863161480030384697791867801600 := by
  rw [add_zero]
  exact ((treeFastOK49 host314 tags314_4).trans (boostFastOK49 host314 tags314_4).symm).trans halfNumber314_49

theorem number314_Grams7 : (treeFast50 host314 tags314_4 + 0) = 365976131470317287149017642553036800 := by
  rw [add_zero]
  exact ((treeFastOK50 host314 tags314_4).trans (halfFastOK50 host314 tags314_4).symm).trans halfNumber314_50

theorem number314_Grams8 : (treeFast51 host314 tags314_4 + 0) = 80916317467878217263252347060966400 := by
  rw [add_zero]
  exact ((treeFastOK51 host314 tags314_4).trans (boostFastOK51 host314 tags314_4).symm).trans halfNumber314_51

theorem number314_Grams9 : (symFast53 host314 tags314_3 + 0) = 17049687449411558300191502397235200 := by
  rw [add_zero]
  exact ((symFastOK53 host314 tags314_3).trans (quadFastOK53 host314 computedSymm314 tags314_3 tagOK314_3).symm).trans halfNumber314_53

theorem number314_Grams10 : (symFast54 host314 tags314_3 + 0) = -26259029234479976421843830321971200 := by
  rw [add_zero]
  exact ((symFastOK54 host314 tags314_3).trans (quadFastOK54 host314 computedSymm314 tags314_3 tagOK314_3).symm).trans halfNumber314_54

end Erdos23Certificate90H8Core
