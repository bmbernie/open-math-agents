import WeightedSwitchGraph
import WeightedSwitch92Seed04Check00

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak8_006
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 9) tree :=
  (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2)))
theorem closed : tree.checkUnsat 39 = true := by decide +kernel
def certificate : CertifiedSeed 9 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 9 verified.all 39 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak8_006
end Erdos23SwitchSat
