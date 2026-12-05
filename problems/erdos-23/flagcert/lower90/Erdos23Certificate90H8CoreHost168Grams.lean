import Erdos23Certificate90H8CoreHost168GramsMemoPureB38B41B47B51
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8HostPadding

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core Erdos23Enumeration

private theorem computedSymm168 : Symmetric host168 := by
  have eq : host168 = Erdos23Enumeration.matrix 8 17046291 := Erdos23Certificate90H8.padded_eq 17046291 padding168 (by decide +kernel)
  rw [eq]
  exact fun x y => adj_symm _ _ _

theorem number168_Grams0 : (treeFast38 host168 tags168_4 + 0) = 556876351545294415642273487732797440 := by
  rw [add_zero]
  exact ((treeFastOK38 host168 tags168_4).trans (boostFastOK38 host168 tags168_4).symm).trans halfNumber168_38

theorem number168_Grams1 : (treeFast41 host168 tags168_4 + 0) = 240766655544801184969633546638213120 := by
  rw [add_zero]
  exact ((treeFastOK41 host168 tags168_4).trans (boostFastOK41 host168 tags168_4).symm).trans halfNumber168_41

theorem number168_Grams2 : (symFast44 host168 tags168_2 + 0) = -3237579156669844083711643459584000 := by
  rw [add_zero]
  exact ((symFastOK44 host168 tags168_2).trans (quadFastOK44 host168 computedSymm168 tags168_2 tagOK168_2).symm).trans halfNumber168_44

theorem number168_Grams3 : (treeFast46 host168 tags168_4 + 0) = -17519993207309291941443728777564160 := by
  rw [add_zero]
  exact ((treeFastOK46 host168 tags168_4).trans (halfFastOK46 host168 tags168_4).symm).trans halfNumber168_46

theorem number168_Grams4 : (treeFast47 host168 tags168_4 + 0) = 163296626505266029158802444293058560 := by
  rw [add_zero]
  exact ((treeFastOK47 host168 tags168_4).trans (boostFastOK47 host168 tags168_4).symm).trans halfNumber168_47

theorem number168_Grams5 : (symFast48 host168 tags168_3 + 0) = 53325965530606137409410708638361600 := by
  rw [add_zero]
  exact ((symFastOK48 host168 tags168_3).trans (quadFastOK48 host168 computedSymm168 tags168_3 tagOK168_3).symm).trans halfNumber168_48

theorem number168_Grams6 : (treeFast49 host168 tags168_4 + 0) = 318291536991582910619682678187130880 := by
  rw [add_zero]
  exact ((treeFastOK49 host168 tags168_4).trans (halfFastOK49 host168 tags168_4).symm).trans halfNumber168_49

theorem number168_Grams7 : (treeFast50 host168 tags168_4 + 0) = 401888251945431041644793175709777920 := by
  rw [add_zero]
  exact ((treeFastOK50 host168 tags168_4).trans (halfFastOK50 host168 tags168_4).symm).trans halfNumber168_50

theorem number168_Grams8 : (treeFast51 host168 tags168_4 + 0) = -167133140312115550383013226621875200 := by
  rw [add_zero]
  exact ((treeFastOK51 host168 tags168_4).trans (boostFastOK51 host168 tags168_4).symm).trans halfNumber168_51

theorem number168_Grams9 : (symFast53 host168 tags168_3 + 0) = -15348085961752419456685274879385600 := by
  rw [add_zero]
  exact ((symFastOK53 host168 tags168_3).trans (quadFastOK53 host168 computedSymm168 tags168_3 tagOK168_3).symm).trans halfNumber168_53

theorem number168_Grams10 : (symFast54 host168 tags168_3 + 0) = -342019347910168944544982896420454400 := by
  rw [add_zero]
  exact ((symFastOK54 host168 tags168_3).trans (quadFastOK54 host168 computedSymm168 tags168_3 tagOK168_3).symm).trans halfNumber168_54

end Erdos23Certificate90H8Core
