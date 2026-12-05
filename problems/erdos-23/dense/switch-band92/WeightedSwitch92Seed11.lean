import WeightedSwitchGraph
import WeightedSwitch92Seed11Check00
import WeightedSwitch92Seed11Check01
import WeightedSwitch92Seed11Check02
import WeightedSwitch92Seed11Check03
import WeightedSwitch92Seed11Check04

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_004
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.bucket checked3) (.split (.bucket checked4) (.bucket checked5)))) (.split (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))) (.split (.bucket checked9) (.split (.bucket checked10) (.bucket checked11))))) (.split (.split (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14))) (.split (.bucket checked15) (.split (.bucket checked16) (.bucket checked17)))) (.split (.split (.bucket checked18) (.split (.bucket checked19) (.bucket checked20))) (.split (.split (.bucket checked21) (.bucket checked22)) (.split (.bucket checked23) (.bucket checked24)))))) (.split (.split (.split (.split (.bucket checked25) (.split (.bucket checked26) (.bucket checked27))) (.split (.bucket checked28) (.split (.bucket checked29) (.bucket checked30)))) (.split (.split (.bucket checked31) (.split (.bucket checked32) (.bucket checked33))) (.split (.split (.bucket checked34) (.bucket checked35)) (.split (.bucket checked36) (.bucket checked37))))) (.split (.split (.split (.bucket checked38) (.split (.bucket checked39) (.bucket checked40))) (.split (.bucket checked41) (.split (.bucket checked42) (.bucket checked43)))) (.split (.split (.bucket checked44) (.split (.bucket checked45) (.bucket checked46))) (.split (.split (.bucket checked47) (.bucket checked48)) (.split (.bucket checked49) (.bucket checked50)))))))
theorem closed : tree.checkUnsat 814 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 814 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak9_004
end Erdos23SwitchSat
