import IndependentCoreTightSeeds27Window0000
import IndependentCoreTightSeeds27Window0128
import IndependentCoreTightSeeds27Window0256
import IndependentCoreTightSeeds27Window0384
import IndependentCoreTightSeeds27Window0512
import IndependentCoreTightSeeds27Window0640
import IndependentCoreTightSeeds27Window0768
import IndependentCoreTightSeeds27Window0896
import IndependentCoreTightSeeds27Window1024
import IndependentCoreTightSeeds27Window1152
import IndependentCoreTightSeeds27Window1280
import IndependentCoreTightSeeds27Window1408
import IndependentCoreTightSeeds27Window1536
import IndependentCoreTightSeeds27Window1664
import IndependentCoreTightSeeds27Window1792

namespace IndependentCoreTightSeeds27

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covered : ∀ seed ∈ tightSeeds 27 IndependentCoreTails9.words,
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  simp only [IndependentCoreTails9.words, IndependentCoreTails9.moves, List.map_append, tightSeeds_append]
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window0000.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window0128.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window0256.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window0384.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window0512.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window0640.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window0768.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window0896.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window1024.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window1152.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window1280.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window1408.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window1536.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds27Window1664.checked ?_
  exact IndependentCoreTightSeeds27Window1792.checked

end IndependentCoreTightSeeds27
