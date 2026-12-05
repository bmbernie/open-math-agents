import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows0 : List (Term 13) := [
  ⟨2000000, .cut 0x2ff, -21⟩,
  ⟨2000000, .cut 0x1f, -20⟩
]
theorem checked0 : verifies 85 9 4 12 0x39c0f83ee31f0000000 rows0 = true := by decide +kernel

def rows1 : List (Term 13) := [
  ⟨857143, .cut 0xd7f, -14⟩,
  ⟨571429, .cut 0x2ff, -20⟩,
  ⟨571429, .cut 0x9e, -20⟩,
  ⟨285714, .cut 0x6f, -21⟩
]
theorem checked1 : verifies 85 9 4 12 0x1bc4f13c671e0200000 rows1 = true := by decide +kernel

def rows2 : List (Term 13) := [
  ⟨1043956, .degreeUpper 10, 4⟩,
  ⟨1043956, .degreeUpper 11, 4⟩,
  ⟨384615, .cut 0xff, -24⟩,
  ⟨1043956, .cut 0x3ff, -16⟩,
  ⟨329670, .cut 0xf, -17⟩,
  ⟨219780, .cut 0x7c, -18⟩
]
theorem checked2 : verifies 85 9 4 12 0x1dc3e0f80f0f0600000 rows2 = true := by decide +kernel

def rows3 : List (Term 13) := [
  ⟨460526, .cut 0xe80, -18⟩,
  ⟨372807, .cut 0x2ff, -20⟩,
  ⟨482456, .cut 0xdff, -11⟩,
  ⟨438596, .cut 0xffc, -14⟩,
  ⟨263158, .cut 0x21c, -17⟩,
  ⟨416667, .cut 0x1f, -20⟩
]
theorem checked3 : verifies 85 9 4 12 0x3f00f83f631c0600000 rows3 = true := by decide +kernel

def rows4 : List (Term 13) := [
  ⟨601504, .cut 0x77f, -14⟩,
  ⟨150376, .cut 0xff, -24⟩,
  ⟨225564, .cut 0x8ff, -19⟩,
  ⟨676692, .cut 0xbc, -20⟩,
  ⟨451128, .cut 0x5f, -22⟩
]
theorem checked4 : verifies 85 9 4 12 0x17c279783c3c0600000 rows4 = true := by decide +kernel

def rows5 : List (Term 13) := [
  ⟨136986, .cut 0x77f, -14⟩,
  ⟨684932, .cut 0xff, -24⟩,
  ⟨273973, .cut 0x7ff, -11⟩,
  ⟨136986, .cut 0x3c, -17⟩,
  ⟨547945, .cut 0xbc, -20⟩
]
theorem checked5 : verifies 85 9 4 12 0x1dc279783c3c0600000 rows5 = true := by decide +kernel

def rows6 : List (Term 13) := [
  ⟨1428571, .degreeUpper 10, 4⟩,
  ⟨238095, .cut 0x7f, -26⟩,
  ⟨1428571, .cut 0x3ff, -16⟩,
  ⟨476190, .cut 0xf, -17⟩,
  ⟨714286, .cut 0x79, -18⟩
]
theorem checked6 : verifies 85 9 4 12 0x1dc3c8f20f070e00000 rows6 = true := by decide +kernel

def rows7 : List (Term 13) := [
  ⟨816327, .degreeUpper 10, 4⟩,
  ⟨816327, .degreeUpper 11, 4⟩,
  ⟨714286, .cut 0x1ff, -20⟩,
  ⟨816327, .cut 0x3ff, -16⟩,
  ⟨408163, .cut 0xf, -17⟩,
  ⟨510204, .cut 0x79, -18⟩
]
theorem checked7 : verifies 85 9 4 12 0x1f83c8f20f070e00000 rows7 = true := by decide +kernel

def rows8 : List (Term 13) := [
  ⟨1085714, .degreeUpper 10, 4⟩,
  ⟨1085714, .degreeUpper 11, 4⟩,
  ⟨400000, .cut 0x17f, -23⟩,
  ⟨1085714, .cut 0x3ff, -16⟩,
  ⟨342857, .cut 0xf, -17⟩,
  ⟨228571, .cut 0x7c, -18⟩
]
theorem checked8 : verifies 85 9 4 12 0x1dc3e0f80f0b0e00000 rows8 = true := by decide +kernel

def rows9 : List (Term 13) := [
  ⟨265487, .cut 0x47f, -21⟩,
  ⟨2035398, .cut 0x3ff, -15⟩,
  ⟨884956, .cut 0xf, -17⟩,
  ⟨1858407, .cut 0x76, -19⟩
]
theorem checked9 : verifies 85 9 4 12 0x1d83b0f20f0f0e00000 rows9 = true := by decide +kernel

def rows10 : List (Term 13) := [
  ⟨1351351, .degreeUpper 10, 4⟩,
  ⟨1351351, .degreeUpper 11, 4⟩,
  ⟨315315, .cut 0x7f, -26⟩,
  ⟨1351351, .cut 0x3ff, -15⟩,
  ⟨360360, .cut 0xf, -17⟩,
  ⟨135135, .cut 0x79, -18⟩
]
theorem checked10 : verifies 85 9 4 12 0x1dc3c8f20f0f0e00000 rows10 = true := by decide +kernel

def rows11 : List (Term 13) := [
  ⟨1217949, .degreeUpper 10, 4⟩,
  ⟨1217949, .degreeUpper 11, 4⟩,
  ⟨448718, .cut 0xff, -23⟩,
  ⟨1217949, .cut 0x3ff, -15⟩,
  ⟨384615, .cut 0xf, -17⟩,
  ⟨256410, .cut 0x79, -18⟩
]
theorem checked11 : verifies 85 9 4 12 0x1f83c8f20f0f0e00000 rows11 = true := by decide +kernel

def rows12 : List (Term 13) := [
  ⟨2063492, .cut 0x3ff, -15⟩,
  ⟨317460, .cut 0x407, -17⟩,
  ⟨317460, .cut 0xf8, -17⟩,
  ⟨1269841, .cut 0x79, -17⟩
]
theorem checked12 : verifies 85 9 4 12 0x1d83c9f00f0f0e00000 rows12 = true := by decide +kernel

def rows13 : List (Term 13) := [
  ⟨555556, .degreeUpper 11, 4⟩,
  ⟨1666667, .cut 0x1ff, -20⟩,
  ⟨1111111, .cut 0x47, -17⟩
]
theorem checked13 : verifies 85 9 4 12 0x1fc3c88e47380e00000 rows13 = true := by decide +kernel

def rows14 : List (Term 13) := [
  ⟨192308, .cut 0x7f, -26⟩,
  ⟨961538, .cut 0x8ff, -18⟩,
  ⟨769231, .cut 0x7ff, -11⟩,
  ⟨1153846, .cut 0x39, -18⟩
]
theorem checked14 : verifies 85 9 4 12 0x1dc2787239390e00000 rows14 = true := by decide +kernel

def rows15 : List (Term 13) := [
  ⟨370370, .cut 0xff, -23⟩,
  ⟨740741, .cut 0x8ff, -18⟩,
  ⟨740741, .cut 0x7ff, -11⟩,
  ⟨1111111, .cut 0x39, -18⟩
]
theorem checked15 : verifies 85 9 4 12 0x1f82787239390e00000 rows15 = true := by decide +kernel

end Alpha12MaskChecks
