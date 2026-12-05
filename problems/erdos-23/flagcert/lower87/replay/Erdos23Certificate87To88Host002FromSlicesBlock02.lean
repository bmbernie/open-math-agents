import Erdos23Certificate87To88Host002SliceGroup7Checked
import Erdos23Certificate87To88Host002SliceGroup8Direct
import Erdos23Certificate87To88Blocks

namespace Erdos23Certificate87To88
open Erdos23Enumeration
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem remainder : score9 (packedMatrix 8 0x21) + score10 (packedMatrix 8 0x21) =
    (0) := by decide +kernel

theorem sliced2Value2 : block2 0x21 = (95905843430619246272064000) := by
  simp only [block2, checked2Group7, checked2Group8, add_assoc, remainder]
  decide +kernel

end Erdos23Certificate87To88
