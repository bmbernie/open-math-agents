import Erdos23Certificate90H8CoreHost064GramsHalfPure
import Erdos23Certificate90H8CoreHalf38Proof
import Erdos23Certificate90H8CoreHalf41Proof
import Erdos23Certificate90H8CoreHalf44Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreHalf47Proof
import Erdos23Certificate90H8CoreHalf48Proof
import Erdos23Certificate90H8CoreHalf49Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreHalf51Proof
import Erdos23Certificate90H8CoreHalf53Proof
import Erdos23Certificate90H8CoreHalf54Proof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 20000

open Erd23Core

theorem number64_Grams0 : (treeFast38 host64 tags64_4 + 0) = 0 := by
  rw [add_zero]
  exact ((treeFastOK38 host64 tags64_4).trans (halfFastOK38 host64 tags64_4).symm).trans halfNumber64_38

theorem number64_Grams1 : (treeFast41 host64 tags64_4 + 0) = 160432954749798781615600616746260480 := by
  rw [add_zero]
  exact ((treeFastOK41 host64 tags64_4).trans (halfFastOK41 host64 tags64_4).symm).trans halfNumber64_41

theorem number64_Grams2 : (symFast44 host64 tags64_2 + 0) = -18526376105101530793099195711488000 := by
  rw [add_zero]
  exact ((symFastOK44 host64 tags64_2).trans (halfFastOK44 host64 tags64_2).symm).trans halfNumber64_44

theorem number64_Grams3 : (treeFast46 host64 tags64_4 + 0) = 100587379473474767849987636450918400 := by
  rw [add_zero]
  exact ((treeFastOK46 host64 tags64_4).trans (halfFastOK46 host64 tags64_4).symm).trans halfNumber64_46

theorem number64_Grams4 : (treeFast47 host64 tags64_4 + 0) = -5660504722054296360870094023168000 := by
  rw [add_zero]
  exact ((treeFastOK47 host64 tags64_4).trans (halfFastOK47 host64 tags64_4).symm).trans halfNumber64_47

theorem number64_Grams5 : (symFast48 host64 tags64_3 + 0) = -45210961512874550704675829404262400 := by
  rw [add_zero]
  exact ((symFastOK48 host64 tags64_3).trans (halfFastOK48 host64 tags64_3).symm).trans halfNumber64_48

theorem number64_Grams6 : (treeFast49 host64 tags64_4 + 0) = 942067280414610661830426605979832320 := by
  rw [add_zero]
  exact ((treeFastOK49 host64 tags64_4).trans (halfFastOK49 host64 tags64_4).symm).trans halfNumber64_49

theorem number64_Grams7 : (treeFast50 host64 tags64_4 + 0) = 701532255124411498413072995757834240 := by
  rw [add_zero]
  exact ((treeFastOK50 host64 tags64_4).trans (halfFastOK50 host64 tags64_4).symm).trans halfNumber64_50

theorem number64_Grams8 : (treeFast51 host64 tags64_4 + 0) = 21536768341116605755888280088376320 := by
  rw [add_zero]
  exact ((treeFastOK51 host64 tags64_4).trans (halfFastOK51 host64 tags64_4).symm).trans halfNumber64_51

theorem number64_Grams9 : (symFast53 host64 tags64_3 + 0) = 73506252908334535174713050870169600 := by
  rw [add_zero]
  exact ((symFastOK53 host64 tags64_3).trans (halfFastOK53 host64 tags64_3).symm).trans halfNumber64_53

theorem number64_Grams10 : (symFast54 host64 tags64_3 + 0) = 24733941169612976697024492414566400 := by
  rw [add_zero]
  exact ((symFastOK54 host64 tags64_3).trans (halfFastOK54 host64 tags64_3).symm).trans halfNumber64_54

end Erdos23Certificate90H8Core
