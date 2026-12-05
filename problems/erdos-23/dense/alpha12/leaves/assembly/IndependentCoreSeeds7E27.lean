import IndependentCoreSeeds7E27Window0000

namespace IndependentCoreSeeds7E27

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 18000
set_option maxHeartbeats 0

theorem covered : ∀ seed ∈ seedsFor 6 7 27 IndependentCoreTails7.words,
    SeedCovered 6 7 IndependentCoreTargets.table seed := IndependentCoreSeeds7E27Window0000.covered

end IndependentCoreSeeds7E27
