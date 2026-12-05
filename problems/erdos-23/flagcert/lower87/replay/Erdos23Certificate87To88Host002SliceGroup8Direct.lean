import Erdos23Certificate87To88Blocks

namespace Erdos23Certificate87To88
open Erdos23Enumeration
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem checked2Group8 : score8 (packedMatrix 8 0x21) = (201177441005479328407104000) := by
  decide +kernel

end Erdos23Certificate87To88
