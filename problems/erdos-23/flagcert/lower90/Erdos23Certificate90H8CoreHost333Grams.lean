import Erdos23Certificate90H8CoreHost333GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost333GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm333 : Symmetric host333 := by
  have eq : host333 = Erdos23Enumeration.matrix 8 4266419 := Erdos23Certificate90H8.padded_eq 4266419 padding333 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number333_Grams0 : (treeFast38 host333 tags333_4 + 0) = 3138393143966717423620929499249950720 := by
  rw [add_zero]
  exact ((treeFastOK38 host333 tags333_4).trans (boostFastOK38 host333 tags333_4).symm).trans halfNumber333_38

theorem number333_Grams1 : (treeFast41 host333 tags333_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host333 tags333_4).trans (boostFastOK41 host333 tags333_4).symm).trans halfNumber333_41

theorem number333_Grams2 : (symFast44 host333 tags333_2 + 0) = 478393301979545034016967162580172800 := by
  rw [add_zero]
  exact ((symFastOK44 host333 tags333_2).trans (quadFastOK44 host333 computedSymm333 tags333_2 tagOK333_2).symm).trans halfNumber333_44

theorem number333_Grams3 : (treeFast46 host333 tags333_4 + 0) = -1911224642518380318849774713308446720 := by
  rw [add_zero]
  exact ((treeFastOK46 host333 tags333_4).trans (halfFastOK46 host333 tags333_4).symm).trans halfNumber333_46

theorem number333_Grams4 : (treeFast47 host333 tags333_4 + 0) = -934677073869191479465875935251660800 := by
  rw [add_zero]
  exact ((treeFastOK47 host333 tags333_4).trans (boostFastOK47 host333 tags333_4).symm).trans halfNumber333_47

theorem number333_Grams5 : (symFast48 host333 tags333_3 + 0) = 1420963345291354388232923827281715200 := by
  rw [add_zero]
  exact ((symFastOK48 host333 tags333_3).trans (quadFastOK48 host333 computedSymm333 tags333_3 tagOK333_3).symm).trans halfNumber333_48

theorem number333_Grams6 : (treeFast49 host333 tags333_4 + 0) = -2602058754974751646781065617501388800 := by
  rw [add_zero]
  exact ((treeFastOK49 host333 tags333_4).trans (boostFastOK49 host333 tags333_4).symm).trans halfNumber333_49

theorem number333_Grams7 : (treeFast50 host333 tags333_4 + 0) = 1652864675502772577416418380431360000 := by
  rw [add_zero]
  exact ((treeFastOK50 host333 tags333_4).trans (halfFastOK50 host333 tags333_4).symm).trans halfNumber333_50

theorem number333_Grams8 : (treeFast51 host333 tags333_4 + 0) = 1475920576008574122034540080898928640 := by
  rw [add_zero]
  exact ((treeFastOK51 host333 tags333_4).trans (boostFastOK51 host333 tags333_4).symm).trans halfNumber333_51

theorem number333_Grams9 : (symFast53 host333 tags333_3 + 0) = -421573659122607511648735996494336000 := by
  rw [add_zero]
  exact ((symFastOK53 host333 tags333_3).trans (quadFastOK53 host333 computedSymm333 tags333_3 tagOK333_3).symm).trans halfNumber333_53

theorem number333_Grams10 : (symFast54 host333 tags333_3 + 0) = 790896962747097981146141181090201600 := by
  rw [add_zero]
  exact ((symFastOK54 host333 tags333_3).trans (quadFastOK54 host333 computedSymm333 tags333_3 tagOK333_3).symm).trans halfNumber333_54

end Erdos23Certificate90H8Core
