import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded14 : Array Nat := #[0x72, 0x1, 0x88, 0x4, 0x1, 0x1, 0x1, 0x4]
def V14 : Matrix 8 := fromRows 8 padded14

end Erdos23Certificate87To88Core
