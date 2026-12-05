import Erdos23Certificate90H8CoreHost238GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm238 : Symmetric host238 := by
  have eq : host238 = Erdos23Enumeration.matrix 8 2163 := Erdos23Certificate90H8.padded_eq 2163 padding238 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number238_Grams0 : (treeFast38 host238 tags238_4 + 0) = -113696608297787623370041380927406080 := by
  rw [add_zero]
  exact ((treeFastOK38 host238 tags238_4).trans (boostFastOK38 host238 tags238_4).symm).trans halfNumber238_38

theorem number238_Grams1 : (treeFast41 host238 tags238_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK41 host238 tags238_4).trans (boostFastOK41 host238 tags238_4).symm).trans halfNumber238_41

theorem number238_Grams2 : (symFast44 host238 tags238_2 + 0) = 38645532148174396722729584610508800 := by
  rw [add_zero]
  exact ((symFastOK44 host238 tags238_2).trans (quadFastOK44 host238 computedSymm238 tags238_2 tagOK238_2).symm).trans halfNumber238_44

theorem number238_Grams3 : (treeFast46 host238 tags238_4 + 0) = -1273251847168354606312220044480512000 := by
  rw [add_zero]
  exact ((treeFastOK46 host238 tags238_4).trans (halfFastOK46 host238 tags238_4).symm).trans halfNumber238_46

theorem number238_Grams4 : (treeFast47 host238 tags238_4 + 0) = -268889877291563459335025849450065920 := by
  rw [add_zero]
  exact ((treeFastOK47 host238 tags238_4).trans (boostFastOK47 host238 tags238_4).symm).trans halfNumber238_47

theorem number238_Grams5 : (symFast48 host238 tags238_3 + 0) = 98865481619343469204317214058803200 := by
  rw [add_zero]
  exact ((symFastOK48 host238 tags238_3).trans (quadFastOK48 host238 computedSymm238 tags238_3 tagOK238_3).symm).trans halfNumber238_48

theorem number238_Grams6 : (treeFast49 host238 tags238_4 + 0) = -1399882339489213235029698268187443200 := by
  rw [add_zero]
  exact ((treeFastOK49 host238 tags238_4).trans (boostFastOK49 host238 tags238_4).symm).trans halfNumber238_49

theorem number238_Grams7 : (treeFast50 host238 tags238_4 + 0) = -997224831046163738987699554273443840 := by
  rw [add_zero]
  exact ((treeFastOK50 host238 tags238_4).trans (halfFastOK50 host238 tags238_4).symm).trans halfNumber238_50

theorem number238_Grams8 : (treeFast51 host238 tags238_4 + 0) = -19586004684930399488702995972515840 := by
  rw [add_zero]
  exact ((treeFastOK51 host238 tags238_4).trans (boostFastOK51 host238 tags238_4).symm).trans halfNumber238_51

theorem number238_Grams9 : (symFast53 host238 tags238_3 + 0) = 203352817456757024950253798733926400 := by
  rw [add_zero]
  exact ((symFastOK53 host238 tags238_3).trans (quadFastOK53 host238 computedSymm238 tags238_3 tagOK238_3).symm).trans halfNumber238_53

theorem number238_Grams10 : (symFast54 host238 tags238_3 + 0) = 448561524566727061209856129558118400 := by
  rw [add_zero]
  exact ((symFastOK54 host238 tags238_3).trans (quadFastOK54 host238 computedSymm238 tags238_3 tagOK238_3).symm).trans halfNumber238_54

end Erdos23Certificate90H8Core
