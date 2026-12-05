import IndependentCoreTightSeeds26Window0000
import IndependentCoreTightSeeds26Window0128
import IndependentCoreTightSeeds26Window0256
import IndependentCoreTightSeeds26Window0384
import IndependentCoreTightSeeds26Window0512
import IndependentCoreTightSeeds26Window0640
import IndependentCoreTightSeeds26Window0768
import IndependentCoreTightSeeds26Window0896
import IndependentCoreTightSeeds26Window1024
import IndependentCoreTightSeeds26Window1152
import IndependentCoreTightSeeds26Window1280
import IndependentCoreTightSeeds26Window1408
import IndependentCoreTightSeeds26Window1536
import IndependentCoreTightSeeds26Window1664
import IndependentCoreTightSeeds26Window1792

namespace IndependentCoreTightSeeds26

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covered : ∀ seed ∈ tightSeeds 26 IndependentCoreTails9.words,
    TightSeedCovered IndependentCoreTightLeafData.table seed := by
  simp only [IndependentCoreTails9.words, IndependentCoreTails9.moves, List.map_append, tightSeeds_append]
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window0000.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window0128.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window0256.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window0384.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window0512.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window0640.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window0768.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window0896.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window1024.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window1152.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window1280.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window1408.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window1536.checked ?_
  refine tightSeedsCovered_append IndependentCoreTightSeeds26Window1664.checked ?_
  exact IndependentCoreTightSeeds26Window1792.checked

end IndependentCoreTightSeeds26
