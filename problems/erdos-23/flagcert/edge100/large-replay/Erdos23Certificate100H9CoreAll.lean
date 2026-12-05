import Erdos23Certificate100H9CorePart000
import Erdos23Certificate100H9CorePart010
import Erdos23Certificate100H9CorePart020
import Erdos23Certificate100H9CorePart030
import Erdos23Certificate100H9CorePart040
import Erdos23Certificate100H9CorePart050
import Erdos23Certificate100H9CorePart060
import Erdos23Certificate100H9CorePart070
import Erdos23Certificate100H9CorePart080
import Erdos23Certificate100H9CorePart090
import Erdos23Certificate100H9CorePart100

namespace Erdos23Certificate100H9Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

def total (B : Matrix 9) (tags : List (RootTag 9)) : Int :=
  block0 B tags + (block10 B tags + (block20 B tags + (block30 B tags + (block40 B tags + (block50 B tags + (block60 B tags + (block70 B tags + (block80 B tags + (block90 B tags + (block100 B tags + 0))))))))))

end Erdos23Certificate100H9Core
