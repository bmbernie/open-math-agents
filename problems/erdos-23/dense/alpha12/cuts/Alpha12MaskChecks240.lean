import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows240 : List (Term 13) := [
  ⟨39526, .cut 0x260, -12⟩,
  ⟨316206, .cut 0x47f, -20⟩,
  ⟨553360, .cut 0x3ff, -14⟩,
  ⟨553360, .cut 0x40c, -14⟩,
  ⟨553360, .cut 0xf, -17⟩,
  ⟨592885, .cut 0x7c, -21⟩
]
theorem checked240 : verifies 85 9 4 12 0x1f03e1640f0e1818400 rows240 = true := by decide +kernel

def rows241 : List (Term 13) := [
  ⟨231481, .cut 0x660, -15⟩,
  ⟨46296, .cut 0x740, -15⟩,
  ⟨46296, .cut 0x27f, -20⟩,
  ⟨509259, .cut 0x5ff, -14⟩,
  ⟨509259, .cut 0x7fc, -18⟩,
  ⟨509259, .cut 0xf, -18⟩,
  ⟨555556, .cut 0x7c, -20⟩
]
theorem checked241 : verifies 85 9 4 12 0x1f03e01e930e1818400 rows241 = true := by decide +kernel

def rows242 : List (Term 13) := [
  ⟨478261, .cut 0x360, -16⟩,
  ⟨1130435, .cut 0x3fe, -17⟩,
  ⟨260870, .cut 0xc0c, -16⟩,
  ⟨260870, .cut 0xf, -16⟩,
  ⟨869565, .cut 0xf0, -15⟩,
  ⟨347826, .cut 0x7c, -19⟩
]
theorem checked242 : verifies 85 9 4 12 0x1f0781640f0f1818400 rows242 = true := by decide +kernel

def rows243 : List (Term 13) := [
  ⟨275424, .cut 0x4bf, -20⟩,
  ⟨508475, .cut 0x37f, -18⟩,
  ⟨402542, .cut 0xff, -21⟩,
  ⟨105932, .cut 0x7fe, -13⟩,
  ⟨656780, .cut 0x30c, -15⟩,
  ⟨656780, .cut 0x92, -14⟩,
  ⟨105932, .cut 0x93, -17⟩
]
theorem checked243 : verifies 85 9 4 12 0xf81f0b893921818400 rows243 = true := by decide +kernel

def rows244 : List (Term 13) := [
  ⟨421286, .edgesLower, -59⟩,
  ⟨587583, .cut 0x860, -13⟩,
  ⟨343681, .cut 0xb40, -17⟩,
  ⟨254989, .cut 0x37f, -18⟩,
  ⟨11086, .cut 0x9fe, -16⟩,
  ⟨498891, .cut 0xbfc, -16⟩,
  ⟨133038, .cut 0x30c, -16⟩,
  ⟨11086, .cut 0x1f, -18⟩,
  ⟨443459, .cut 0x16c, -20⟩
]
theorem checked244 : verifies 85 9 4 12 0x5b00f8d8b2921818400 rows244 = true := by decide +kernel

def rows245 : List (Term 13) := [
  ⟨975610, .cut 0x6bf, -17⟩,
  ⟨121951, .cut 0x17f, -21⟩,
  ⟨406504, .cut 0x601, -12⟩,
  ⟨406504, .cut 0x403, -12⟩,
  ⟨975610, .cut 0x12c, -17⟩,
  ⟨121951, .cut 0x1f, -21⟩
]
theorem checked245 : verifies 85 9 4 12 0x7c0f8d92c921818400 rows245 = true := by decide +kernel

def rows246 : List (Term 13) := [
  ⟨58824, .cut 0x5df, -16⟩,
  ⟨588235, .cut 0x6c0, -17⟩,
  ⟨441176, .cut 0x2ff, -18⟩,
  ⟨1000000, .cut 0x7f9, -18⟩,
  ⟨58824, .cut 0x3e, -18⟩,
  ⟨808824, .cut 0xd9, -20⟩
]
theorem checked246 : verifies 85 9 4 12 0x3646c87d07180c30400 rows246 = true := by decide +kernel

def rows247 : List (Term 13) := [
  ⟨1000000, .cut 0x4ff, -18⟩,
  ⟨142857, .cut 0xbfe, -14⟩,
  ⟨285714, .cut 0xff9, -13⟩,
  ⟨1142857, .cut 0x419, -17⟩,
  ⟨142857, .cut 0x1f, -20⟩
]
theorem checked247 : verifies 85 9 4 12 0x3e00fe4c19190c30400 rows247 = true := by decide +kernel

def rows248 : List (Term 13) := [
  ⟨509383, .cut 0x720, -14⟩,
  ⟨1206434, .cut 0x7fe, -14⟩,
  ⟨26810, .cut 0x7f9, -16⟩,
  ⟨348525, .cut 0x1b, -17⟩,
  ⟨348525, .cut 0x1d, -17⟩,
  ⟨938338, .cut 0xf8, -21⟩
]
theorem checked248 : verifies 85 9 4 12 0x3e07c03a1b190c30400 rows248 = true := by decide +kernel

def rows249 : List (Term 13) := [
  ⟨548332, .cut 0x6c0, -16⟩,
  ⟨299604, .cut 0xff, -21⟩,
  ⟨84794, .cut 0x7fe, -13⟩,
  ⟨627473, .cut 0x7f9, -17⟩,
  ⟨39570, .cut 0x19, -13⟩,
  ⟨248728, .cut 0x1e, -17⟩,
  ⟨293951, .cut 0x1b, -17⟩,
  ⟨175240, .cut 0xf8, -21⟩
]
theorem checked249 : verifies 85 9 4 12 0x3e07c0361e190c30400 rows249 = true := by decide +kernel

def rows250 : List (Term 13) := [
  ⟨476190, .cut 0xcdf, -16⟩,
  ⟨238095, .cut 0x6bf, -17⟩,
  ⟨238095, .cut 0x97f, -17⟩,
  ⟨476190, .cut 0xc01, -14⟩,
  ⟨476190, .cut 0x407, -17⟩,
  ⟨476190, .cut 0x819, -17⟩
]
theorem checked250 : verifies 85 9 4 12 0x7d532f019073030400 rows250 = true := by decide +kernel

def rows251 : List (Term 13) := [
  ⟨153061, .cut 0xadf, -15⟩,
  ⟨255102, .cut 0x6bf, -17⟩,
  ⟨306122, .cut 0xe80, -17⟩,
  ⟨510204, .cut 0xa01, -14⟩,
  ⟨306122, .cut 0x606, -17⟩,
  ⟨714286, .cut 0xf87, -20⟩,
  ⟨306122, .cut 0x3e, -19⟩
]
theorem checked251 : verifies 85 9 4 12 0xa1c1f0b278073030400 rows251 = true := by decide +kernel

def rows252 : List (Term 13) := [
  ⟨869565, .cut 0x2bf, -20⟩,
  ⟨628019, .cut 0x57f, -17⟩,
  ⟨1207729, .cut 0x206, -14⟩,
  ⟨579710, .cut 0x78, -15⟩,
  ⟨96618, .cut 0x87, -16⟩
]
theorem checked252 : verifies 85 9 4 12 0xf81f10e78073030400 rows252 = true := by decide +kernel

def rows253 : List (Term 13) := [
  ⟨194175, .cut 0x920, -13⟩,
  ⟨679612, .cut 0xd40, -17⟩,
  ⟨194175, .cut 0x57f, -17⟩,
  ⟨776699, .cut 0xdf9, -17⟩,
  ⟨388350, .cut 0x1f, -19⟩,
  ⟨582524, .cut 0x178, -20⟩
]
theorem checked253 : verifies 85 9 4 12 0x5e00f94c78073030400 rows253 = true := by decide +kernel

def rows254 : List (Term 13) := [
  ⟨824742, .cut 0x4bf, -20⟩,
  ⟨618557, .cut 0x801, -10⟩,
  ⟨1185567, .cut 0x406, -14⟩,
  ⟨51546, .cut 0x87, -18⟩,
  ⟨515464, .cut 0x1f, -23⟩
]
theorem checked254 : verifies 85 9 4 12 0x7c1f0b287073030400 rows254 = true := by decide +kernel

def rows255 : List (Term 13) := [
  ⟨388889, .cut 0x4bf, -20⟩,
  ⟨55556, .cut 0x37f, -17⟩,
  ⟨944444, .cut 0x7fe, -14⟩,
  ⟨500000, .cut 0x406, -14⟩,
  ⟨444444, .cut 0x87, -17⟩,
  ⟨833333, .cut 0x3e, -21⟩
]
theorem checked255 : verifies 85 9 4 12 0xf81f0b287073030400 rows255 = true := by decide +kernel

end Alpha12MaskChecks
