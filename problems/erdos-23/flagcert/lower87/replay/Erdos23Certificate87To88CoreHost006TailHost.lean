import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded6 : Array Nat := #[0xc2, 0x1, 0x8, 0x4, 0x20, 0x10, 0x1, 0x1]
def V6 : Matrix 8 := fromRows 8 padded6

end Erdos23Certificate87To88Core
