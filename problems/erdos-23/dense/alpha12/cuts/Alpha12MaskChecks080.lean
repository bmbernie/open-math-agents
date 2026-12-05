import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows80 : List (Term 13) := [
  ⟨408163, .degreeUpper 9, 6⟩,
  ⟨408163, .cut 0xa7f, -16⟩,
  ⟨2244898, .cut 0x1ff, -18⟩,
  ⟨1224490, .cut 0x7, -14⟩,
  ⟨1938776, .cut 0x3c, -16⟩,
  ⟨306122, .cut 0x3f, -26⟩
]
theorem checked80 : verifies 85 9 4 12 0xfc1d87838070e18000 rows80 = true := by decide +kernel

def rows81 : List (Term 13) := [
  ⟨2000000, .degreeUpper 9, 5⟩,
  ⟨2000000, .cut 0xe00, -15⟩,
  ⟨666667, .cut 0xff8, -17⟩,
  ⟨1000000, .cut 0xfc3, -18⟩,
  ⟨333333, .cut 0xfc0, -26⟩
]
theorem checked81 : verifies 85 9 4 12 0x3f001d87838070e18000 rows81 = true := by decide +kernel

def rows82 : List (Term 13) := [
  ⟨1666667, .cut 0x27f, -21⟩,
  ⟨555556, .cut 0x1ff, -18⟩,
  ⟨1111111, .cut 0x7, -14⟩,
  ⟨555556, .cut 0x3c, -17⟩
]
theorem checked82 : verifies 85 9 4 12 0xfc1e87838070e18000 rows82 = true := by decide +kernel

def rows83 : List (Term 13) := [
  ⟨1698113, .cut 0xd80, -19⟩,
  ⟨377358, .cut 0xe00, -15⟩,
  ⟨1320755, .cut 0xff8, -17⟩,
  ⟨566038, .cut 0xfc3, -19⟩
]
theorem checked83 : verifies 85 9 4 12 0x3f001e87838070e18000 rows83 = true := by decide +kernel

def rows84 : List (Term 13) := [
  ⟨645161, .cut 0x63f, -20⟩,
  ⟨322581, .cut 0x1ff, -18⟩,
  ⟨967742, .cut 0x403, -14⟩,
  ⟨322581, .cut 0x7, -14⟩,
  ⟨322581, .cut 0x3f, -25⟩
]
theorem checked84 : verifies 85 9 4 12 0xfc1d8b838070e18000 rows84 = true := by decide +kernel

def rows85 : List (Term 13) := [
  ⟨555556, .cut 0xe00, -15⟩,
  ⟨833333, .cut 0xff8, -17⟩,
  ⟨833333, .cut 0x7c0, -21⟩
]
theorem checked85 : verifies 85 9 4 12 0x1f001f07839070e18000 rows85 = true := by decide +kernel

def rows86 : List (Term 13) := [
  ⟨263158, .cut 0xc3f, -18⟩,
  ⟨657895, .cut 0x1ff, -18⟩,
  ⟨723684, .cut 0x803, -14⟩,
  ⟨460526, .cut 0x7c, -19⟩,
  ⟨328947, .cut 0x3b, -21⟩
]
theorem checked86 : verifies 85 9 4 12 0xec3e07839070e18000 rows86 = true := by decide +kernel

def rows87 : List (Term 13) := [
  ⟨588235, .cut 0x1ff, -18⟩,
  ⟨588235, .cut 0x403, -14⟩,
  ⟨588235, .cut 0x3b, -21⟩
]
theorem checked87 : verifies 85 9 4 12 0xec1f0b839070e18000 rows87 = true := by decide +kernel

def rows88 : List (Term 13) := [
  ⟨165680, .cut 0xc3f, -18⟩,
  ⟨816568, .cut 0x1ff, -18⟩,
  ⟨828402, .cut 0x403, -13⟩,
  ⟨189349, .cut 0x5c, -16⟩,
  ⟨579882, .cut 0x3d, -21⟩
]
theorem checked88 : verifies 85 9 4 12 0xf41f0b839070e18000 rows88 = true := by decide +kernel

def rows89 : List (Term 13) := [
  ⟨162980, .cut 0x63f, -19⟩,
  ⟨803260, .cut 0x1ff, -18⟩,
  ⟨814901, .cut 0x403, -13⟩,
  ⟨186263, .cut 0x5c, -16⟩,
  ⟨570431, .cut 0x3e, -21⟩
]
theorem checked89 : verifies 85 9 4 12 0xf81f0b839070e18000 rows89 = true := by decide +kernel

def rows90 : List (Term 13) := [
  ⟨512821, .cut 0xd80, -17⟩,
  ⟨512821, .cut 0x1ff, -18⟩,
  ⟨512821, .cut 0xc03, -16⟩,
  ⟨769231, .cut 0x7c, -19⟩
]
theorem checked90 : verifies 85 9 4 12 0x6e03e0b839070e18000 rows90 = true := by decide +kernel

def rows91 : List (Term 13) := [
  ⟨1104651, .cut 0x67f, -16⟩,
  ⟨697674, .cut 0x1ff, -18⟩,
  ⟨1395349, .cut 0x403, -13⟩,
  ⟨58140, .cut 0x39, -17⟩,
  ⟨697674, .cut 0x78, -15⟩,
  ⟨406977, .cut 0x3f, -25⟩
]
theorem checked91 : verifies 85 9 4 12 0xfc1e0f039070e18000 rows91 = true := by decide +kernel

def rows92 : List (Term 13) := [
  ⟨666667, .cut 0x63f, -19⟩,
  ⟨1000000, .cut 0x1ff, -18⟩,
  ⟨1000000, .cut 0x403, -14⟩,
  ⟨666667, .cut 0x78, -15⟩,
  ⟨333333, .cut 0x3b, -22⟩
]
theorem checked92 : verifies 85 9 4 12 0xec1f0f039070e18000 rows92 = true := by decide +kernel

def rows93 : List (Term 13) := [
  ⟨353982, .cut 0x67f, -16⟩,
  ⟨973451, .cut 0x1ff, -18⟩,
  ⟨442478, .cut 0xc03, -17⟩,
  ⟨884956, .cut 0x78, -15⟩,
  ⟨353982, .cut 0x3f, -24⟩
]
theorem checked93 : verifies 85 9 4 12 0xfc2e0f039070e18000 rows93 = true := by decide +kernel

def rows94 : List (Term 13) := [
  ⟨1438356, .degreeUpper 0, 4⟩,
  ⟨547945, .degreeUpper 1, 4⟩,
  ⟨753425, .cut 0x1ff, -18⟩,
  ⟨958904, .cut 0x7, -15⟩,
  ⟨479452, .cut 0x3c, -16⟩,
  ⟨410959, .cut 0x1f, -23⟩
]
theorem checked94 : verifies 85 9 4 12 0x7c1d8783c070e18000 rows94 = true := by decide +kernel

def rows95 : List (Term 13) := [
  ⟨1785714, .cut 0x1ff, -18⟩,
  ⟨714286, .cut 0x7, -14⟩,
  ⟨1428571, .cut 0x3c, -17⟩,
  ⟨357143, .cut 0x3d, -22⟩
]
theorem checked95 : verifies 85 9 4 12 0xf41d8783c070e18000 rows95 = true := by decide +kernel

end Alpha12MaskChecks
