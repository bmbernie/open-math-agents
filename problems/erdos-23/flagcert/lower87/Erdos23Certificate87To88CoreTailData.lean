import Erdos23Certificate87To88CoreData

namespace Erdos23Certificate87To88Core
open Erd23Core

def tail0 (B : Matrix 8) : Int := g8 B + (g9 B + (g10 B + 0))

def tail1 (B : Matrix 8) : Int := g11 B + (g12 B + (g13 B + (g14 B + (g15 B + (g16 B + (g17 B + (g18 B + 0)))))))

def tail2 (B : Matrix 8) : Int := g19 B + (g20 B + (g21 B + (g22 B + (g23 B + (g24 B + (g25 B + (g26 B + 0)))))))

def tail3 (B : Matrix 8) : Int := g27 B + (g28 B + (g29 B + (g30 B + (g31 B + (g32 B + (g33 B + (g34 B + 0)))))))

def tail4 (B : Matrix 8) : Int := g35 B + (g36 B + (g37 B + (g38 B + (g39 B + (g40 B + (g41 B + (g42 B + (g43 B + (g44 B + 0)))))))))

def tail (B : Matrix 8) : Int := tail0 B + (tail1 B + (tail2 B + (tail3 B + (tail4 B + 0))))

end Erdos23Certificate87To88Core
