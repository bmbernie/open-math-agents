import Erdos23Certificate100H9CoreAll
import Erdos23Certificate100H9LargeScore
import Erdos23Certificate100H9CoreCheck000
import Erdos23Certificate100H9CoreCheck010
import Erdos23Certificate100H9CoreCheck020
import Erdos23Certificate100H9CoreCheck030
import Erdos23Certificate100H9CoreCheck040
import Erdos23Certificate100H9CoreCheck050
import Erdos23Certificate100H9CoreCheck060
import Erdos23Certificate100H9CoreCheck070
import Erdos23Certificate100H9CoreCheck080
import Erdos23Certificate100H9CoreCheck090
import Erdos23Certificate100H9CoreCheck100

namespace Erdos23Certificate100H9
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

theorem total_eq (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.total B tags = Erdos23Certificate100H9Large.score B := by
  unfold Erdos23Certificate100H9Core.total Erdos23Certificate100H9Large.score Erdos23Certificate100H9Large.cache evaluateWithCache
  simp only [Erdos23Certificate100H9Core.block0, Erdos23Certificate100H9Core.block10, Erdos23Certificate100H9Core.block20, Erdos23Certificate100H9Core.block30, Erdos23Certificate100H9Core.block40, Erdos23Certificate100H9Core.block50, Erdos23Certificate100H9Core.block60, Erdos23Certificate100H9Core.block70, Erdos23Certificate100H9Core.block80, Erdos23Certificate100H9Core.block90, Erdos23Certificate100H9Core.block100, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_assoc, add_zero,
    taggedGroup0 B tags valid recognized, taggedGroup1 B tags valid recognized, taggedGroup2 B tags valid recognized, taggedGroup3 B tags valid recognized, taggedGroup4 B tags valid recognized, taggedGroup5 B tags valid recognized, taggedGroup6 B tags valid recognized, taggedGroup7 B tags valid recognized, taggedGroup8 B tags valid recognized, taggedGroup9 B tags valid recognized, taggedGroup10 B tags valid recognized, taggedGroup11 B tags valid recognized, taggedGroup12 B tags valid recognized, taggedGroup13 B tags valid recognized, taggedGroup14 B tags valid recognized, taggedGroup15 B tags valid recognized, taggedGroup16 B tags valid recognized, taggedGroup17 B tags valid recognized, taggedGroup18 B tags valid recognized, taggedGroup19 B tags valid recognized, taggedGroup20 B tags valid recognized, taggedGroup21 B tags valid recognized, taggedGroup22 B tags valid recognized, taggedGroup23 B tags valid recognized, taggedGroup24 B tags valid recognized, taggedGroup25 B tags valid recognized, taggedGroup26 B tags valid recognized, taggedGroup27 B tags valid recognized, taggedGroup28 B tags valid recognized, taggedGroup29 B tags valid recognized, taggedGroup30 B tags valid recognized, taggedGroup31 B tags valid recognized, taggedGroup32 B tags valid recognized, taggedGroup33 B tags valid recognized, taggedGroup34 B tags valid recognized, taggedGroup35 B tags valid recognized, taggedGroup36 B tags valid recognized, taggedGroup37 B tags valid recognized, taggedGroup38 B tags valid recognized, taggedGroup39 B tags valid recognized, taggedGroup40 B tags valid recognized, taggedGroup41 B tags valid recognized, taggedGroup42 B tags valid recognized, taggedGroup43 B tags valid recognized, taggedGroup44 B tags valid recognized, taggedGroup45 B tags valid recognized, taggedGroup46 B tags valid recognized, taggedGroup47 B tags valid recognized, taggedGroup48 B tags valid recognized, taggedGroup49 B tags valid recognized, taggedGroup50 B tags valid recognized, taggedGroup51 B tags valid recognized, taggedGroup52 B tags valid recognized, taggedGroup53 B tags valid recognized, taggedGroup54 B tags valid recognized, taggedGroup55 B tags valid recognized, taggedGroup56 B tags valid recognized, taggedGroup57 B tags valid recognized, taggedGroup58 B tags valid recognized, taggedGroup59 B tags valid recognized, taggedGroup60 B tags valid recognized, taggedGroup61 B tags valid recognized, taggedGroup62 B tags valid recognized, taggedGroup63 B tags valid recognized, taggedGroup64 B tags valid recognized, taggedGroup65 B tags valid recognized, taggedGroup66 B tags valid recognized, taggedGroup67 B tags valid recognized, taggedGroup68 B tags valid recognized, taggedGroup69 B tags valid recognized, taggedGroup70 B tags valid recognized, taggedGroup71 B tags valid recognized, taggedGroup72 B tags valid recognized, taggedGroup73 B tags valid recognized, taggedGroup74 B tags valid recognized, taggedGroup75 B tags valid recognized, taggedGroup76 B tags valid recognized, taggedGroup77 B tags valid recognized, taggedGroup78 B tags valid recognized, taggedGroup79 B tags valid recognized, taggedGroup80 B tags valid recognized, taggedGroup81 B tags valid recognized, taggedGroup82 B tags valid recognized, taggedGroup83 B tags valid recognized, taggedGroup84 B tags valid recognized, taggedGroup85 B tags valid recognized, taggedGroup86 B tags valid recognized, taggedGroup87 B tags valid recognized, taggedGroup88 B tags valid recognized, taggedGroup89 B tags valid recognized, taggedGroup90 B tags valid recognized, taggedGroup91 B tags valid recognized, taggedGroup92 B tags valid recognized, taggedGroup93 B tags valid recognized, taggedGroup94 B tags valid recognized, taggedGroup95 B tags valid recognized, taggedGroup96 B tags valid recognized, taggedGroup97 B tags valid recognized, taggedGroup98 B tags valid recognized, taggedGroup99 B tags valid recognized, taggedGroup100 B tags valid recognized, taggedGroup101 B tags valid recognized, taggedGroup102 B tags valid recognized, taggedGroup103 B tags valid recognized, taggedGroup104 B tags valid recognized, taggedGroup105 B tags valid recognized, taggedGroup106 B tags valid recognized]

end Erdos23Certificate100H9
