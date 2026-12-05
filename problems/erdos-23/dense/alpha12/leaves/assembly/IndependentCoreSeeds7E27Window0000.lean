import IndependentCoreHeavy0052
import IndependentCoreHeavy0060
import IndependentCoreHeavy0075
import IndependentCoreHeavy0085
import IndependentCoreLight0001
import IndependentCoreLight0002
import IndependentCoreLight0003
import IndependentCoreLight0004
import IndependentCoreLight0005
import IndependentCoreLight0006
import IndependentCoreSeedCoverage
import IndependentCoreTails7
import IndependentCoreTargets

namespace IndependentCoreSeeds7E27Window0000

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 18000
set_option maxHeartbeats 0

private def expected : List SharpTailSeed := [
  ⟨27, 0x44b, 22⟩,
  ⟨27, 0x844b, 21⟩,
  ⟨27, 0x84b, 22⟩,
  ⟨27, 0x10004b, 22⟩,
  ⟨27, 0x1044b, 21⟩,
  ⟨27, 0x73, 22⟩,
  ⟨27, 0x465, 22⟩,
  ⟨27, 0x473, 21⟩,
  ⟨27, 0x8400b, 22⟩,
  ⟨27, 0x8465, 21⟩,
  ⟨27, 0x8473, 20⟩,
  ⟨27, 0x88b, 22⟩,
  ⟨27, 0x8455, 21⟩,
  ⟨27, 0x16d, 21⟩,
  ⟨27, 0x106d, 21⟩,
  ⟨27, 0x56d, 20⟩,
  ⟨27, 0x2104d, 21⟩,
  ⟨27, 0x852d, 20⟩,
  ⟨27, 0x108b, 22⟩,
  ⟨27, 0x10008b, 22⟩,
  ⟨27, 0x2084b, 21⟩,
  ⟨27, 0x4ad, 21⟩,
  ⟨27, 0x40465, 21⟩,
  ⟨27, 0x10473, 20⟩,
  ⟨27, 0x2a3, 22⟩,
  ⟨27, 0x6a3, 21⟩,
  ⟨27, 0x86a3, 20⟩,
  ⟨27, 0x625, 22⟩,
  ⟨27, 0x402d, 22⟩,
  ⟨27, 0xb0b, 21⟩,
  ⟨27, 0x8400d, 22⟩,
  ⟨27, 0x10623, 21⟩,
  ⟨27, 0x100073, 21⟩,
  ⟨27, 0x1070b, 20⟩,
  ⟨27, 0x2084d, 21⟩,
  ⟨27, 0x2a63, 20⟩,
  ⟨27, 0x406a3, 20⟩,
  ⟨27, 0x8052d, 20⟩,
  ⟨27, 0x10016d, 20⟩,
  ⟨27, 0x96d, 20⟩,
  ⟨27, 0x520d, 21⟩,
  ⟨27, 0x44ad, 20⟩,
  ⟨27, 0xd213, 20⟩,
  ⟨27, 0x10713, 20⟩,
  ⟨27, 0x1106d, 20⟩,
  ⟨27, 0x8402d, 21⟩,
  ⟨27, 0x104073, 20⟩,
  ⟨27, 0x8715, 20⟩,
  ⟨27, 0x10010d, 22⟩,
  ⟨27, 0x4108b, 21⟩,
  ⟨27, 0x80625, 21⟩,
  ⟨27, 0x20655, 20⟩,
  ⟨27, 0x1002a3, 21⟩,
  ⟨27, 0x1520b, 20⟩,
  ⟨27, 0x114223, 20⟩,
]

private theorem same : seedsFor 6 7 27 IndependentCoreTails7.words = expected := by
  decide +kernel

theorem covered : ∀ seed ∈ seedsFor 6 7 27 IndependentCoreTails7.words,
    SeedCovered 6 7 IndependentCoreTargets.table seed := by
  rw [same]
  refine seedsCovered_cons IndependentCoreLight.checked0047 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0048 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0049 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0050 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0051 ?_
  refine seedsCovered_cons IndependentCoreHeavy0052.checked ?_
  refine seedsCovered_cons IndependentCoreLight.checked0053 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0054 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0055 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0056 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0057 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0058 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0059 ?_
  refine seedsCovered_cons IndependentCoreHeavy0060.checked ?_
  refine seedsCovered_cons IndependentCoreLight.checked0061 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0062 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0063 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0064 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0065 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0066 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0067 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0068 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0069 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0070 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0071 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0072 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0073 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0074 ?_
  refine seedsCovered_cons IndependentCoreHeavy0075.checked ?_
  refine seedsCovered_cons IndependentCoreLight.checked0076 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0077 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0078 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0079 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0080 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0081 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0082 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0083 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0084 ?_
  refine seedsCovered_cons IndependentCoreHeavy0085.checked ?_
  refine seedsCovered_cons IndependentCoreLight.checked0086 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0087 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0088 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0089 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0090 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0091 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0092 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0093 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0094 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0095 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0096 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0097 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0098 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0099 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0100 ?_
  refine seedsCovered_cons IndependentCoreLight.checked0101 ?_
  exact seedsCovered_nil 6 7 IndependentCoreTargets.table

end IndependentCoreSeeds7E27Window0000
