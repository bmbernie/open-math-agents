import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows64 : List (Term 13) := [
  ⟨606061, .cut 0x73f, -17⟩,
  ⟨303030, .cut 0xff, -22⟩,
  ⟨1212121, .cut 0x8ff, -18⟩,
  ⟨1515152, .cut 0x78, -17⟩
]
theorem checked64 : verifies 85 9 4 12 0xfc078f078780e08000 rows64 = true := by decide +kernel

def rows65 : List (Term 13) := [
  ⟨660377, .cut 0x6bf, -17⟩,
  ⟨566038, .cut 0x17f, -22⟩,
  ⟨660377, .cut 0x4e, -17⟩,
  ⟨283019, .cut 0x37, -20⟩
]
theorem checked65 : verifies 85 9 4 12 0xfc1b89c4e311c08000 rows65 = true := by decide +kernel

def rows66 : List (Term 13) := [
  ⟨589255, .cut 0xebf, -14⟩,
  ⟨225303, .cut 0x37f, -19⟩,
  ⟨51993, .cut 0xcff, -14⟩,
  ⟨121317, .cut 0xe01, -16⟩,
  ⟨779896, .cut 0x14e, -20⟩,
  ⟨554593, .cut 0x3f, -21⟩
]
theorem checked66 : verifies 85 9 4 12 0xfca709cf0311c08000 rows66 = true := by decide +kernel

def rows67 : List (Term 13) := [
  ⟨250000, .cut 0x77f, -15⟩,
  ⟨250000, .cut 0xff, -22⟩,
  ⟨250000, .cut 0x7fe, -14⟩,
  ⟨750000, .cut 0x33, -17⟩,
  ⟨500000, .cut 0x7e, -23⟩
]
theorem checked67 : verifies 85 9 4 12 0x1f83e066b1321c08000 rows67 = true := by decide +kernel

def rows68 : List (Term 13) := [
  ⟨545455, .cut 0x6bf, -17⟩,
  ⟨545455, .cut 0x97f, -17⟩,
  ⟨909091, .cut 0x4e, -17⟩,
  ⟨363636, .cut 0x3f, -24⟩
]
theorem checked68 : verifies 85 9 4 12 0xfc1a89c4e331c08000 rows68 = true := by decide +kernel

def rows69 : List (Term 13) := [
  ⟨1351351, .cut 0x6bf, -17⟩,
  ⟨270270, .cut 0x87f, -22⟩,
  ⟨540541, .cut 0x97f, -18⟩,
  ⟨540541, .cut 0x4e, -16⟩,
  ⟨810811, .cut 0xb1, -14⟩
]
theorem checked69 : verifies 85 9 4 12 0xfc5889c4e331c08000 rows69 = true := by decide +kernel

def rows70 : List (Term 13) := [
  ⟨386266, .cut 0x3c0, -15⟩,
  ⟨128755, .cut 0x87f, -21⟩,
  ⟨1373391, .cut 0x3ff, -13⟩,
  ⟨1201717, .cut 0xf, -18⟩,
  ⟨1416309, .cut 0x76, -19⟩
]
theorem checked70 : verifies 85 9 4 12 0x1d83c06c0f0f1e08000 rows70 = true := by decide +kernel

def rows71 : List (Term 13) := [
  ⟨291262, .cut 0x87f, -21⟩,
  ⟨291262, .cut 0x47f, -21⟩,
  ⟨970874, .cut 0x3fe, -17⟩,
  ⟨679612, .cut 0xf, -17⟩,
  ⟨582524, .cut 0x76, -20⟩
]
theorem checked71 : verifies 85 9 4 12 0x1d83a0e40f0f1e08000 rows71 = true := by decide +kernel

def rows72 : List (Term 13) := [
  ⟨370370, .cut 0xbff, -11⟩,
  ⟨740741, .cut 0xdc, -20⟩,
  ⟨740741, .cut 0x3f, -24⟩
]
theorem checked72 : verifies 85 9 4 12 0xfc6e05e1c1c0618000 rows72 = true := by decide +kernel

def rows73 : List (Term 13) := [
  ⟨909091, .cut 0x4ff, -19⟩,
  ⟨909091, .cut 0xbff, -11⟩,
  ⟨909091, .cut 0x41c, -17⟩
]
theorem checked73 : verifies 85 9 4 12 0x3f00fe461c1c0618000 rows73 = true := by decide +kernel

def rows74 : List (Term 13) := [
  ⟨925926, .cut 0xff, -22⟩,
  ⟨740741, .cut 0x7fc, -17⟩,
  ⟨185185, .cut 0x1d, -17⟩,
  ⟨555556, .cut 0x1e, -17⟩,
  ⟨185185, .cut 0xfc, -24⟩
]
theorem checked74 : verifies 85 9 4 12 0x3f07603c1d1c0618000 rows74 = true := by decide +kernel

def rows75 : List (Term 13) := [
  ⟨303030, .cut 0xb3f, -17⟩,
  ⟨606061, .cut 0xf8, -20⟩,
  ⟨606061, .cut 0x3f, -24⟩
]
theorem checked75 : verifies 85 9 4 12 0xfc7c03e38380a18000 rows75 = true := by decide +kernel

def rows76 : List (Term 13) := [
  ⟨833333, .cut 0x73f, -17⟩,
  ⟨625000, .cut 0xff, -22⟩,
  ⟨208333, .cut 0x78, -17⟩,
  ⟨208333, .cut 0xb8, -17⟩,
  ⟨208333, .cut 0x3f, -24⟩
]
theorem checked76 : verifies 85 9 4 12 0xfc0f97078380a18000 rows76 = true := by decide +kernel

def rows77 : List (Term 13) := [
  ⟨731707, .cut 0x73f, -17⟩,
  ⟨243902, .cut 0xff, -22⟩,
  ⟨975610, .cut 0x8ff, -18⟩,
  ⟨243902, .cut 0x303, -15⟩,
  ⟨1219512, .cut 0x78, -17⟩
]
theorem checked77 : verifies 85 9 4 12 0xfc0797078780a18000 rows77 = true := by decide +kernel

def rows78 : List (Term 13) := [
  ⟨1290323, .cut 0x380, -13⟩,
  ⟨483871, .cut 0x3ff, -15⟩,
  ⟨322581, .cut 0x7f8, -20⟩,
  ⟨806452, .cut 0x1f8, -25⟩
]
theorem checked78 : verifies 85 9 4 12 0x7e0dc0f01c070e18000 rows78 = true := by decide +kernel

def rows79 : List (Term 13) := [
  ⟨1200000, .cut 0x1c0, -14⟩,
  ⟨400000, .cut 0x3ff, -15⟩,
  ⟨1200000, .cut 0x7fc, -17⟩,
  ⟨400000, .cut 0x1f8, -25⟩
]
theorem checked79 : verifies 85 9 4 12 0x7e0bc1701c070e18000 rows79 = true := by decide +kernel

end Alpha12MaskChecks
