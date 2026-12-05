import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded10 : Array Nat := #[0x32, 0x1, 0x8, 0x4, 0x1, 0x1, 0x0, 0x0]
def V10 : Matrix 8 := fromRows 8 padded10

end Erdos23Certificate87To88Core
