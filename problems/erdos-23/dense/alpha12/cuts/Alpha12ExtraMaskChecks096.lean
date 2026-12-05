import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows96 : List (Term 13) := [
  ⟨236082, .cut 0xcff, -13⟩,
  ⟨402866, .cut 0xc80, -14⟩,
  ⟨304792, .cut 0x57f, -18⟩,
  ⟨465704, .cut 0x5c0, -17⟩,
  ⟨313014, .cut 0x7cf, -18⟩,
  ⟨331806, .cut 0x3c, -15⟩,
  ⟨91614, .cut 0xdcb, -20⟩,
  ⟨181466, .cut 0x14e, -18⟩,
  ⟨147992, .cut 0x44b, -19⟩
]
theorem checked96 : verifies 85 9 4 12 0x112ca74680b317980000 rows96 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows97 : List (Term 13) := [
  ⟨235445, .edgesLower, -59⟩,
  ⟨316781, .cut 0x6ff, -14⟩,
  ⟨111301, .cut 0x640, -13⟩,
  ⟨522260, .cut 0xc7f, -17⟩,
  ⟨522260, .cut 0xd40, -18⟩,
  ⟨141267, .cut 0xc0a, -17⟩,
  ⟨363870, .cut 0x39, -15⟩,
  ⟨77055, .cut 0xf4b, -20⟩,
  ⟨188356, .cut 0x2b1, -19⟩,
  ⟨141267, .cut 0x44b, -19⟩
]
theorem checked97 : verifies 85 9 4 12 0x112d589680e3915a0000 rows97 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows98 : List (Term 13) := [
  ⟨227273, .edgesLower, -59⟩,
  ⟨75758, .cut 0x77f, -14⟩,
  ⟨227273, .cut 0x640, -13⟩,
  ⟨757576, .cut 0x67f, -18⟩,
  ⟨151515, .cut 0x6c0, -17⟩,
  ⟨681818, .cut 0x39, -15⟩,
  ⟨378788, .cut 0x6db, -21⟩
]
theorem checked98 : verifies 85 9 4 12 0x112f0ca48261a73a0000 rows98 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows99 : List (Term 13) := [
  ⟨719178, .cut 0x77f, -14⟩,
  ⟨376712, .cut 0x4ff, -18⟩,
  ⟨342466, .cut 0x5c0, -17⟩,
  ⟨376712, .cut 0x7cf, -18⟩,
  ⟨34247, .cut 0x7ce, -21⟩,
  ⟨582192, .cut 0x44e, -19⟩
]
theorem checked99 : verifies 85 9 4 12 0x113a270628b396980000 rows99 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows100 : List (Term 13) := [
  ⟨663391, .cut 0xd5f, -17⟩,
  ⟨589681, .cut 0x918, -17⟩,
  ⟨98280, .cut 0x4fe, -21⟩,
  ⟨491400, .cut 0x4e4, -20⟩,
  ⟨343980, .cut 0x45a, -20⟩
]
theorem checked100 : verifies 85 9 4 12 0x116a726021a64320e004 rows100 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows101 : List (Term 13) := [
  ⟨303030, .cut 0x5f7, -18⟩,
  ⟨303030, .cut 0xe7b, -17⟩,
  ⟨909091, .cut 0x4b4, -20⟩,
  ⟨606061, .cut 0x473, -23⟩
]
theorem checked101 : verifies 85 9 4 12 0x11ce5a61034438622200 rows101 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows102 : List (Term 13) := [
  ⟨294118, .cut 0x5f7, -18⟩,
  ⟨441176, .cut 0xe7b, -17⟩,
  ⟨147059, .cut 0xa42, -16⟩,
  ⟨735294, .cut 0x4b4, -20⟩,
  ⟨441176, .cut 0x473, -23⟩
]
theorem checked102 : verifies 85 9 4 12 0x11ce5a610b0438422202 rows102 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows103 : List (Term 13) := [
  ⟨83333, .edgesLower, -59⟩,
  ⟨708333, .cut 0x67f, -18⟩,
  ⟨291667, .cut 0x41c, -17⟩,
  ⟨375000, .cut 0xcfc, -18⟩,
  ⟨583333, .cut 0x79, -18⟩,
  ⟨625000, .cut 0x474, -21⟩
]
theorem checked103 : verifies 85 9 4 12 0x11d03ce061c64f000014 rows103 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows104 : List (Term 13) := [
  ⟨259740, .cut 0xf7f, -11⟩,
  ⟨129870, .cut 0xf77, -14⟩,
  ⟨519481, .cut 0x47f, -24⟩,
  ⟨649351, .cut 0x478, -20⟩,
  ⟨129870, .cut 0x477, -25⟩
]
theorem checked104 : verifies 85 9 4 12 0x11de3c70070700e00030 rows104 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows105 : List (Term 13) := [
  ⟨416667, .cut 0x5bf, -18⟩,
  ⟨625000, .cut 0xcc0, -18⟩,
  ⟨416667, .cut 0xdcb, -20⟩,
  ⟨416667, .cut 0x13c, -19⟩
]
theorem checked105 : verifies 85 9 4 12 0x122c9e4680b4369c0000 rows105 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows106 : List (Term 13) := [
  ⟨689252, .cut 0xc88, -18⟩,
  ⟨280374, .cut 0x708, -17⟩,
  ⟨46729, .cut 0x843, -15⟩,
  ⟨654206, .cut 0xf8b, -20⟩,
  ⟨210280, .cut 0x334, -19⟩
]
theorem checked106 : verifies 85 9 4 12 0x122d9a0e843436842200 rows106 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows107 : List (Term 13) := [
  ⟨673077, .cut 0x4ff, -18⟩,
  ⟨673077, .cut 0x590, -17⟩,
  ⟨576923, .cut 0x79b, -21⟩,
  ⟨288462, .cut 0x41b, -19⟩
]
theorem checked107 : verifies 85 9 4 12 0x122e0d8c81b6cc884000 rows107 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows108 : List (Term 13) := [
  ⟨489297, .cut 0x5ff, -14⟩,
  ⟨55046, .cut 0x580, -13⟩,
  ⟨275229, .cut 0x780, -17⟩,
  ⟨324159, .cut 0xac0, -17⟩,
  ⟨324159, .cut 0xcbf, -17⟩,
  ⟨348624, .cut 0x434, -16⟩,
  ⟨593272, .cut 0x39, -15⟩,
  ⟨318043, .cut 0x7b5, -21⟩
]
theorem checked108 : verifies 85 9 4 12 0x12968a894392a35a0000 rows108 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows109 : List (Term 13) := [
  ⟨434783, .cut 0x6ff, -14⟩,
  ⟨1521739, .cut 0x6c0, -18⟩,
  ⟨869565, .cut 0xfc7, -17⟩,
  ⟨434783, .cut 0x60e, -20⟩
]
theorem checked109 : verifies 85 9 4 12 0x131b07063310e71c0000 rows109 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows110 : List (Term 13) := [
  ⟨213740, .cut 0xe00, -14⟩,
  ⟨160305, .cut 0xedf, -13⟩,
  ⟨54526, .cut 0xcef, -17⟩,
  ⟨243184, .cut 0xe04, -17⟩,
  ⟨147219, .cut 0x7ed, -17⟩,
  ⟨167939, .cut 0xc0c, -17⟩,
  ⟨398037, .cut 0xece, -20⟩,
  ⟨251908, .cut 0x1e1, -19⟩,
  ⟨431843, .cut 0x4cc, -20⟩
]
theorem checked110 : verifies 85 9 4 12 0x1330f0a622b0c2491200 rows110 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows111 : List (Term 13) := [
  ⟨200000, .cut 0x7f3, -17⟩,
  ⟨200000, .cut 0xcfd, -17⟩,
  ⟨1000000, .cut 0x532, -20⟩,
  ⟨800000, .cut 0x4f1, -24⟩
]
theorem checked111 : verifies 85 9 4 12 0x13c699418c1c10413300 rows111 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
