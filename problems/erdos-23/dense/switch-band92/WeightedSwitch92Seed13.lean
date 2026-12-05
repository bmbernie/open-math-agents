import WeightedSwitchGraph
import WeightedSwitch92Seed13Check00
import WeightedSwitch92Seed13Check01
import WeightedSwitch92Seed13Check02
import WeightedSwitch92Seed13Check03

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_009
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))))) (.split (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14)))) (.split (.split (.bucket checked15) (.bucket checked16)) (.split (.bucket checked17) (.split (.bucket checked18) (.bucket checked19)))))) (.split (.split (.split (.split (.bucket checked20) (.bucket checked21)) (.split (.bucket checked22) (.split (.bucket checked23) (.bucket checked24)))) (.split (.split (.bucket checked25) (.bucket checked26)) (.split (.bucket checked27) (.split (.bucket checked28) (.bucket checked29))))) (.split (.split (.split (.bucket checked30) (.bucket checked31)) (.split (.bucket checked32) (.split (.bucket checked33) (.bucket checked34)))) (.split (.split (.bucket checked35) (.split (.bucket checked36) (.bucket checked37))) (.split (.bucket checked38) (.split (.bucket checked39) (.bucket checked40)))))))
theorem closed : tree.checkUnsat 654 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 654 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak9_009
end Erdos23SwitchSat
