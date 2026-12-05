import Erdos23Certificate90H8CoreHost139GramsMemoPureB38B41B47B49B510
import Erdos23Certificate90H8CoreHost139GramsMemoPureB38B41B47B49B511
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

private theorem computedSymm139 : Symmetric host139 := by
  have eq : host139 = Erdos23Enumeration.matrix 8 36767507 := Erdos23Certificate90H8.padded_eq 36767507 padding139 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number139_Grams0 : (treeFast38 host139 tags139_4 + 0) = 327823526402334182488692927898644480 := by
  rw [add_zero]
  exact ((treeFastOK38 host139 tags139_4).trans (boostFastOK38 host139 tags139_4).symm).trans halfNumber139_38

theorem number139_Grams1 : (treeFast41 host139 tags139_4 + 0) = 681547243544254514121924255104010240 := by
  rw [add_zero]
  exact ((treeFastOK41 host139 tags139_4).trans (boostFastOK41 host139 tags139_4).symm).trans halfNumber139_41

theorem number139_Grams2 : (symFast44 host139 tags139_2 + 0) = -46747721085699578087969241292800000 := by
  rw [add_zero]
  exact ((symFastOK44 host139 tags139_2).trans (quadFastOK44 host139 computedSymm139 tags139_2 tagOK139_2).symm).trans halfNumber139_44

theorem number139_Grams3 : (treeFast46 host139 tags139_4 + 0) = -261615963210448956502789106442547200 := by
  rw [add_zero]
  exact ((treeFastOK46 host139 tags139_4).trans (halfFastOK46 host139 tags139_4).symm).trans halfNumber139_46

theorem number139_Grams4 : (treeFast47 host139 tags139_4 + 0) = -49524857923018381968002353403197440 := by
  rw [add_zero]
  exact ((treeFastOK47 host139 tags139_4).trans (boostFastOK47 host139 tags139_4).symm).trans halfNumber139_47

theorem number139_Grams5 : (symFast48 host139 tags139_3 + 0) = -25070043224495041537890843722188800 := by
  rw [add_zero]
  exact ((symFastOK48 host139 tags139_3).trans (quadFastOK48 host139 computedSymm139 tags139_3 tagOK139_3).symm).trans halfNumber139_48

theorem number139_Grams6 : (treeFast49 host139 tags139_4 + 0) = 323000121787930465590158102223912960 := by
  rw [add_zero]
  exact ((treeFastOK49 host139 tags139_4).trans (boostFastOK49 host139 tags139_4).symm).trans halfNumber139_49

theorem number139_Grams7 : (treeFast50 host139 tags139_4 + 0) = 568173749158166582008580642111324160 := by
  rw [add_zero]
  exact ((treeFastOK50 host139 tags139_4).trans (halfFastOK50 host139 tags139_4).symm).trans halfNumber139_50

theorem number139_Grams8 : (treeFast51 host139 tags139_4 + 0) = 38451946202012723863404681352750080 := by
  rw [add_zero]
  exact ((treeFastOK51 host139 tags139_4).trans (boostFastOK51 host139 tags139_4).symm).trans halfNumber139_51

theorem number139_Grams9 : (symFast53 host139 tags139_3 + 0) = 267506649903348182601095522154854400 := by
  rw [add_zero]
  exact ((symFastOK53 host139 tags139_3).trans (quadFastOK53 host139 computedSymm139 tags139_3 tagOK139_3).symm).trans halfNumber139_53

theorem number139_Grams10 : (symFast54 host139 tags139_3 + 0) = 225932585350380773985387663350169600 := by
  rw [add_zero]
  exact ((symFastOK54 host139 tags139_3).trans (quadFastOK54 host139 computedSymm139 tags139_3 tagOK139_3).symm).trans halfNumber139_54

end Erdos23Certificate90H8Core
