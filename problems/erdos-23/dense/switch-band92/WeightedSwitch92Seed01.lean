import WeightedSwitchGraph
import WeightedSwitch92Seed01Check00

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak6_015
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 7) tree :=
  (.split (.bucket checked0) (.bucket checked1))
theorem closed : tree.checkUnsat 18 = true := by decide +kernel
def certificate : CertifiedSeed 7 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 7 verified.all 18 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak6_015
end Erdos23SwitchSat
