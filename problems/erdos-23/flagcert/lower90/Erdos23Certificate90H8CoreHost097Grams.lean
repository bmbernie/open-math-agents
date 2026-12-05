import Erdos23Certificate90H8CoreHost097GramsMemoPureB38B41B47B49B51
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

private theorem computedSymm97 : Symmetric host97 := by
  have eq : host97 = Erdos23Enumeration.matrix 8 19095827 := Erdos23Certificate90H8.padded_eq 19095827 padding97 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number97_Grams0 : (treeFast38 host97 tags97_4 + 0) = -34261347790718409577280479551037440 := by
  rw [add_zero]
  exact ((treeFastOK38 host97 tags97_4).trans (boostFastOK38 host97 tags97_4).symm).trans halfNumber97_38

theorem number97_Grams1 : (treeFast41 host97 tags97_4 + 0) = -1797372213788115451703926718739118080 := by
  rw [add_zero]
  exact ((treeFastOK41 host97 tags97_4).trans (boostFastOK41 host97 tags97_4).symm).trans halfNumber97_41

theorem number97_Grams2 : (symFast44 host97 tags97_2 + 0) = -12113792423442835448040187055308800 := by
  rw [add_zero]
  exact ((symFastOK44 host97 tags97_2).trans (quadFastOK44 host97 computedSymm97 tags97_2 tagOK97_2).symm).trans halfNumber97_44

theorem number97_Grams3 : (treeFast46 host97 tags97_4 + 0) = -12936696632163568181237300819435520 := by
  rw [add_zero]
  exact ((treeFastOK46 host97 tags97_4).trans (halfFastOK46 host97 tags97_4).symm).trans halfNumber97_46

theorem number97_Grams4 : (treeFast47 host97 tags97_4 + 0) = 133249827362025552330412605654650880 := by
  rw [add_zero]
  exact ((treeFastOK47 host97 tags97_4).trans (boostFastOK47 host97 tags97_4).symm).trans halfNumber97_47

theorem number97_Grams5 : (symFast48 host97 tags97_3 + 0) = -3999888704306764040857634297548800 := by
  rw [add_zero]
  exact ((symFastOK48 host97 tags97_3).trans (quadFastOK48 host97 computedSymm97 tags97_3 tagOK97_3).symm).trans halfNumber97_48

theorem number97_Grams6 : (treeFast49 host97 tags97_4 + 0) = 288866535760053045177956181136281600 := by
  rw [add_zero]
  exact ((treeFastOK49 host97 tags97_4).trans (boostFastOK49 host97 tags97_4).symm).trans halfNumber97_49

theorem number97_Grams7 : (treeFast50 host97 tags97_4 + 0) = -696500428576325621850096874907996160 := by
  rw [add_zero]
  exact ((treeFastOK50 host97 tags97_4).trans (halfFastOK50 host97 tags97_4).symm).trans halfNumber97_50

theorem number97_Grams8 : (treeFast51 host97 tags97_4 + 0) = -672904906725007661849633647656960 := by
  rw [add_zero]
  exact ((treeFastOK51 host97 tags97_4).trans (boostFastOK51 host97 tags97_4).symm).trans halfNumber97_51

theorem number97_Grams9 : (symFast53 host97 tags97_3 + 0) = -55189619353123127443673938973491200 := by
  rw [add_zero]
  exact ((symFastOK53 host97 tags97_3).trans (quadFastOK53 host97 computedSymm97 tags97_3 tagOK97_3).symm).trans halfNumber97_53

theorem number97_Grams10 : (symFast54 host97 tags97_3 + 0) = -132673597640263121372623788834816000 := by
  rw [add_zero]
  exact ((symFastOK54 host97 tags97_3).trans (quadFastOK54 host97 computedSymm97 tags97_3 tagOK97_3).symm).trans halfNumber97_54

end Erdos23Certificate90H8Core
