import WeightedSwitchGraph
import WeightedSwitchExtraSeeds00Check00
import WeightedSwitchExtraSeeds00Check01
import WeightedSwitchExtraSeeds00Check02
import WeightedSwitchExtraSeeds00Check03

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH56Seed00
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.bucket checked3))) (.split (.split (.bucket checked4) (.bucket checked5)) (.split (.bucket checked6) (.split (.bucket checked7) (.bucket checked8))))) (.split (.split (.split (.bucket checked9) (.bucket checked10)) (.split (.bucket checked11) (.bucket checked12))) (.split (.split (.bucket checked13) (.bucket checked14)) (.split (.bucket checked15) (.split (.bucket checked16) (.bucket checked17)))))) (.split (.split (.split (.split (.bucket checked18) (.bucket checked19)) (.split (.bucket checked20) (.bucket checked21))) (.split (.split (.bucket checked22) (.bucket checked23)) (.split (.bucket checked24) (.split (.bucket checked25) (.bucket checked26))))) (.split (.split (.split (.bucket checked27) (.bucket checked28)) (.split (.bucket checked29) (.split (.bucket checked30) (.bucket checked31)))) (.split (.split (.bucket checked32) (.bucket checked33)) (.split (.bucket checked34) (.split (.bucket checked35) (.bucket checked36)))))))
theorem closed : tree.checkUnsat 578 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 578 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end ExtraMinH56Seed00
end Erdos23SwitchSat
