import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded7 : Array Nat := #[0x42, 0x81, 0x8, 0x4, 0x20, 0x10, 0x1, 0x2]
def V7 : Matrix 8 := fromRows 8 padded7

end Erdos23Certificate87To88Core
