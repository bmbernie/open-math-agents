import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded8 : Array Nat := #[0x42, 0x1, 0x88, 0x4, 0x20, 0x10, 0x1, 0x4]
def V8 : Matrix 8 := fromRows 8 padded8

end Erdos23Certificate87To88Core
