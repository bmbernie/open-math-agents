import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows96 : List (Term 13) := [
  ⟨2173913, .cut 0x1ff, -18⟩,
  ⟨869565, .cut 0x7, -14⟩,
  ⟨1956522, .cut 0x3c, -16⟩,
  ⟨217391, .cut 0x3f, -26⟩
]
theorem checked96 : verifies 85 9 4 12 0xfc1d8783c070e18000 rows96 = true := by decide +kernel

def rows97 : List (Term 13) := [
  ⟨2500000, .cut 0xe00, -15⟩,
  ⟨1086957, .cut 0xff8, -17⟩,
  ⟨2282609, .cut 0xfc3, -18⟩,
  ⟨326087, .cut 0x7c0, -21⟩
]
theorem checked97 : verifies 85 9 4 12 0x1f001d8783c070e18000 rows97 = true := by decide +kernel

def rows98 : List (Term 13) := [
  ⟨2000000, .cut 0x1ff, -18⟩,
  ⟨800000, .cut 0x7, -13⟩,
  ⟨1800000, .cut 0x3c, -17⟩,
  ⟨200000, .cut 0x3f, -25⟩
]
theorem checked98 : verifies 85 9 4 12 0xfc3c0783c070e18000 rows98 = true := by decide +kernel

def rows99 : List (Term 13) := [
  ⟨1679389, .cut 0x1ff, -18⟩,
  ⟨763359, .cut 0x807, -17⟩,
  ⟨1374046, .cut 0x3c, -16⟩,
  ⟨229008, .cut 0xd8, -15⟩,
  ⟨305344, .cut 0x3f, -24⟩
]
theorem checked99 : verifies 85 9 4 12 0xfc6c0783c070e18000 rows99 = true := by decide +kernel

def rows100 : List (Term 13) := [
  ⟨400000, .cut 0x63f, -19⟩,
  ⟨800000, .cut 0x1ff, -18⟩,
  ⟨1200000, .cut 0x403, -14⟩,
  ⟨400000, .cut 0x3c, -15⟩,
  ⟨400000, .cut 0x3b, -21⟩
]
theorem checked100 : verifies 85 9 4 12 0xec1d8b83c070e18000 rows100 = true := by decide +kernel

def rows101 : List (Term 13) := [
  ⟨256410, .cut 0x63f, -19⟩,
  ⟨769231, .cut 0x1ff, -18⟩,
  ⟨1025641, .cut 0x403, -13⟩,
  ⟨256410, .cut 0x3c, -16⟩,
  ⟨512821, .cut 0x3d, -21⟩
]
theorem checked101 : verifies 85 9 4 12 0xf41d8b83c070e18000 rows101 = true := by decide +kernel

def rows102 : List (Term 13) := [
  ⟨1461538, .cut 0x1ff, -18⟩,
  ⟨153846, .cut 0x807, -17⟩,
  ⟨769231, .cut 0x3c, -15⟩,
  ⟨538462, .cut 0x1b8, -19⟩,
  ⟨384615, .cut 0x3b, -19⟩
]
theorem checked102 : verifies 85 9 4 12 0xecdc0b83c070e18000 rows102 = true := by decide +kernel

def rows103 : List (Term 13) := [
  ⟨416667, .cut 0x63f, -19⟩,
  ⟨833333, .cut 0x1ff, -18⟩,
  ⟨833333, .cut 0x403, -14⟩,
  ⟨416667, .cut 0x78, -15⟩,
  ⟨416667, .cut 0x3b, -22⟩
]
theorem checked103 : verifies 85 9 4 12 0xec1d8f03c070e18000 rows103 = true := by decide +kernel

def rows104 : List (Term 13) := [
  ⟨259740, .cut 0x8c0, -13⟩,
  ⟨432900, .cut 0xc7f, -17⟩,
  ⟨173160, .cut 0x8ff, -17⟩,
  ⟨346320, .cut 0xcfc, -19⟩,
  ⟨649351, .cut 0x7c, -21⟩
]
theorem checked104 : verifies 85 9 4 12 0x1f0199706c5c0e18000 rows104 = true := by decide +kernel

def rows105 : List (Term 13) := [
  ⟨196078, .cut 0x8c0, -14⟩,
  ⟨1568627, .cut 0x380, -13⟩,
  ⟨196078, .cut 0x8ff, -17⟩,
  ⟨1176471, .cut 0xf8, -22⟩
]
theorem checked105 : verifies 85 9 4 12 0x3e0199706c5c0e18000 rows105 = true := by decide +kernel

def rows106 : List (Term 13) := [
  ⟨382263, .cut 0x4bf, -21⟩,
  ⟨198777, .cut 0x37f, -18⟩,
  ⟨137615, .cut 0x3ff, -15⟩,
  ⟨688073, .cut 0x403, -14⟩,
  ⟨275229, .cut 0x93, -17⟩,
  ⟨351682, .cut 0x3f, -24⟩
]
theorem checked106 : verifies 85 9 4 12 0xfc178e893131818000 rows106 = true := by decide +kernel

def rows107 : List (Term 13) := [
  ⟨681818, .cut 0xc40, -14⟩,
  ⟨454545, .cut 0x57f, -18⟩,
  ⟨454545, .cut 0x8ff, -18⟩,
  ⟨909091, .cut 0xdfc, -16⟩,
  ⟨227273, .cut 0x40c, -13⟩,
  ⟨227273, .cut 0x830, -13⟩,
  ⟨909091, .cut 0x7c, -20⟩
]
theorem checked107 : verifies 85 9 4 12 0x1f0879667c301818000 rows107 = true := by decide +kernel

def rows108 : List (Term 13) := [
  ⟨714286, .cut 0x9bf, -17⟩,
  ⟨1071429, .cut 0x803, -13⟩,
  ⟨535714, .cut 0x33, -18⟩,
  ⟨535714, .cut 0x3f, -24⟩
]
theorem checked108 : verifies 85 9 4 12 0xfc3e16433311818000 rows108 = true := by decide +kernel

def rows109 : List (Term 13) := [
  ⟨1190476, .cut 0xd40, -17⟩,
  ⟨476190, .cut 0x2ff, -19⟩,
  ⟨238095, .cut 0xffc, -13⟩,
  ⟨714286, .cut 0x231, -16⟩,
  ⟨595238, .cut 0xb3, -20⟩
]
theorem checked109 : verifies 85 9 4 12 0x1f0599670e311818000 rows109 = true := by decide +kernel

def rows110 : List (Term 13) := [
  ⟨600000, .cut 0x8bf, -20⟩,
  ⟨300000, .cut 0xe80, -16⟩,
  ⟨350000, .cut 0x6ff, -14⟩,
  ⟨800000, .cut 0x803, -15⟩,
  ⟨625000, .cut 0xf, -18⟩,
  ⟨150000, .cut 0xb3, -19⟩
]
theorem checked110 : verifies 85 9 4 12 0x2cc3e01e0f331818000 rows110 = true := by decide +kernel

def rows111 : List (Term 13) := [
  ⟨2222222, .cut 0x3bf, -18⟩,
  ⟨1111111, .cut 0x380, -15⟩,
  ⟨555556, .cut 0x3f3, -20⟩,
  ⟨2222222, .cut 0xa3, -16⟩
]
theorem checked111 : verifies 85 9 4 12 0xe8c519465c5c1818000 rows111 = true := by decide +kernel

end Alpha12MaskChecks
