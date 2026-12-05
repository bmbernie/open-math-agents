import WeightedSwitchGraph
import WeightedSwitch92Seed10Check00
import WeightedSwitch92Seed10Check01

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_003
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.split (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2))) (.split (.split (.bucket checked3) (.bucket checked4)) (.split (.bucket checked5) (.bucket checked6)))) (.split (.split (.split (.bucket checked7) (.bucket checked8)) (.split (.bucket checked9) (.bucket checked10))) (.split (.split (.bucket checked11) (.bucket checked12)) (.split (.bucket checked13) (.bucket checked14)))))
theorem closed : tree.checkUnsat 235 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 235 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak9_003
end Erdos23SwitchSat
