import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded4 : Array Nat := #[0x2, 0x1, 0x8, 0x4, 0x20, 0x10, 0x80, 0x40]
def V4 : Matrix 8 := fromRows 8 padded4

end Erdos23Certificate87To88Core
