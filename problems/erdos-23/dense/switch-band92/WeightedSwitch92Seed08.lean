import WeightedSwitchGraph
import WeightedSwitch92Seed08Check00

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_001
theorem verified : ProofTree.CheckedEntries (tree.checkEntry gain 10) tree :=
  (.split (.bucket checked0) (.split (.bucket checked1) (.bucket checked2)))
theorem closed : tree.checkUnsat 36 = true := by decide +kernel
def certificate : CertifiedSeed 10 :=
  ⟨weights, (by decide +kernel), tree.eliminates gain 10 verified.all 36 closed⟩
def seed : GraphSeed := certificate.toGraphSeed (by decide +kernel)
end m92Weak9_001
end Erdos23SwitchSat
