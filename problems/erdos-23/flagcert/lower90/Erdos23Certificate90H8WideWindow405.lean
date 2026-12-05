import Erdos23Certificate90H8Wide7Checked

namespace Erdos23Certificate90H8Wide7
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erdos23Enumeration

theorem fullHost405 : Erdos23Certificate90H8Group45.group.evaluate (matrix 8 0xcce5b3)
    (degreePrunedRootSource (matrix 8 0xcce5b3) 1 0) = -4631433087247009413769779603637075200 := by
  have valid : checkDeletionWords (h := 7) 0xcce5b3 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[405]?.getD #[]) = true := by decide +kernel
  rw [score8_eq_lookup 0xcce5b3 (FlagHosts8.deletionWitnesses[405]?.getD #[]) valid valuesChecked]
  decide +kernel

theorem fullHost406 : Erdos23Certificate90H8Group45.group.evaluate (matrix 8 0x12ce5b3)
    (degreePrunedRootSource (matrix 8 0x12ce5b3) 1 0) = 162685636353575273798920105835328000 := by
  have valid : checkDeletionWords (h := 7) 0x12ce5b3 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[406]?.getD #[]) = true := by decide +kernel
  rw [score8_eq_lookup 0x12ce5b3 (FlagHosts8.deletionWitnesses[406]?.getD #[]) valid valuesChecked]
  decide +kernel

theorem fullHost407 : Erdos23Certificate90H8Group45.group.evaluate (matrix 8 0x32ce5b3)
    (degreePrunedRootSource (matrix 8 0x32ce5b3) 1 0) = 5297799628686814775482372652750976000 := by
  have valid : checkDeletionWords (h := 7) 0x32ce5b3 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[407]?.getD #[]) = true := by decide +kernel
  rw [score8_eq_lookup 0x32ce5b3 (FlagHosts8.deletionWitnesses[407]?.getD #[]) valid valuesChecked]
  decide +kernel

theorem fullHost408 : Erdos23Certificate90H8Group45.group.evaluate (matrix 8 0x4cce5b3)
    (degreePrunedRootSource (matrix 8 0x4cce5b3) 1 0) = -3434495259150893263151415982782297600 := by
  have valid : checkDeletionWords (h := 7) 0x4cce5b3 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[408]?.getD #[]) = true := by decide +kernel
  rw [score8_eq_lookup 0x4cce5b3 (FlagHosts8.deletionWitnesses[408]?.getD #[]) valid valuesChecked]
  decide +kernel

theorem fullHost409 : Erdos23Certificate90H8Group45.group.evaluate (matrix 8 0xccce5b3)
    (degreePrunedRootSource (matrix 8 0xccce5b3) 1 0) = 5360160555039997409218945754779238400 := by
  have valid : checkDeletionWords (h := 7) 0xccce5b3 FlagHosts7.masks7
      (FlagHosts8.deletionWitnesses[409]?.getD #[]) = true := by decide +kernel
  rw [score8_eq_lookup 0xccce5b3 (FlagHosts8.deletionWitnesses[409]?.getD #[]) valid valuesChecked]
  decide +kernel

end Erdos23Certificate90H8Wide7
