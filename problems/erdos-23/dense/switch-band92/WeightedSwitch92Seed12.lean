import WeightedSwitchGraph
import WeightedSwitch92Seed12Check00
import WeightedSwitch92Seed12Check01

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_005
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9))))) (.split (.split (.split (.bucket checked10) (.bucket checked11)) (.split (.bucket checked12) (.split (.bucket checked13) (.bucket checked14)))) (.split (.split (.bucket checked15) (.bucket checked16)) (.split (.bucket checked17) (.split (.bucket checked18) (.bucket checked19))))))
theorem closed : tree.checkUnsat 320 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 320 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak9_005
end Erdos23SwitchSat
