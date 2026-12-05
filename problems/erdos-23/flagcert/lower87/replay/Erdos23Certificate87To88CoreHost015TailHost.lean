import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded15 : Array Nat := #[0x32, 0x41, 0x8, 0x4, 0x1, 0x1, 0x2, 0x0]
def V15 : Matrix 8 := fromRows 8 padded15

end Erdos23Certificate87To88Core
