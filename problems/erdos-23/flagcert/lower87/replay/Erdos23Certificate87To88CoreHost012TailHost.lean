import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded12 : Array Nat := #[0xf2, 0x1, 0x8, 0x4, 0x1, 0x1, 0x1, 0x1]
def V12 : Matrix 8 := fromRows 8 padded12

end Erdos23Certificate87To88Core
