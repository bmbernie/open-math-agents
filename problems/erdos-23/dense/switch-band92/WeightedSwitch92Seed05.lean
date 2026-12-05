import WeightedSwitchGraph
import WeightedSwitch92Seed05Check00

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak8_012
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.split (.split (.bucket checked0) (.bucket checked1)) (.split (.bucket checked2) (.split (.bucket checked3) (.bucket checked4)))) (.split (.split (.bucket checked5) (.bucket checked6)) (.split (.bucket checked7) (.split (.bucket checked8) (.bucket checked9)))))
theorem closed : tree.checkUnsat 153 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 verified.all 153 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak8_012
end Erdos23SwitchSat
