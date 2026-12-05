import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded13 : Array Nat := #[0x72, 0x81, 0x8, 0x4, 0x1, 0x1, 0x1, 0x2]
def V13 : Matrix 8 := fromRows 8 padded13

end Erdos23Certificate87To88Core
