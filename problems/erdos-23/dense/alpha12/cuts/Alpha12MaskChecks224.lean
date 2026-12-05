import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows224 : List (Term 13) := [
  ⟨408163, .cut 0x17f, -21⟩,
  ⟨1224490, .cut 0x6ff, -14⟩,
  ⟨102041, .cut 0x802, -10⟩,
  ⟨1020408, .cut 0x1f, -22⟩
]
theorem checked224 : verifies 85 9 4 12 0x7c2e85c2e931810400 rows224 = true := by decide +kernel

def rows225 : List (Term 13) := [
  ⟨740741, .cut 0x6ff, -14⟩,
  ⟨740741, .cut 0x9fe, -16⟩,
  ⟨370370, .cut 0x2e, -19⟩,
  ⟨740741, .cut 0x3e, -22⟩
]
theorem checked225 : verifies 85 9 4 12 0xf82e85c2e931810400 rows225 = true := by decide +kernel

def rows226 : List (Term 13) := [
  ⟨368664, .cut 0xe80, -19⟩,
  ⟨184332, .cut 0x6ff, -14⟩,
  ⟨322581, .cut 0x7fd, -14⟩,
  ⟨414747, .cut 0xef3, -17⟩,
  ⟨184332, .cut 0xfd1, -20⟩,
  ⟨276498, .cut 0x5d, -17⟩,
  ⟨460829, .cut 0x6d0, -20⟩
]
theorem checked226 : verifies 85 9 4 12 0x1b402e85c2e931810400 rows226 = true := by decide +kernel

def rows227 : List (Term 13) := [
  ⟨285714, .cut 0x8bf, -19⟩,
  ⟨428571, .cut 0x37f, -18⟩,
  ⟨571429, .cut 0x4ff, -18⟩,
  ⟨285714, .cut 0x802, -10⟩,
  ⟨857143, .cut 0x30c, -16⟩,
  ⟨857143, .cut 0x93, -17⟩
]
theorem checked227 : verifies 85 9 4 12 0xf82e85c93931810400 rows227 = true := by decide +kernel

def rows228 : List (Term 13) := [
  ⟨128783, .cut 0xadf, -16⟩,
  ⟨167418, .cut 0x37f, -18⟩,
  ⟨457180, .cut 0xb00, -14⟩,
  ⟨476497, .cut 0xa01, -14⟩,
  ⟨186735, .cut 0x30c, -17⟩,
  ⟨566645, .cut 0xf4d, -19⟩,
  ⟨328397, .cut 0x3e, -18⟩,
  ⟨64392, .cut 0x24d, -20⟩
]
theorem checked228 : verifies 85 9 4 12 0x9341f09ab2931810400 rows228 = true := by decide +kernel

def rows229 : List (Term 13) := [
  ⟨202985, .cut 0x3a0, -15⟩,
  ⟨95522, .cut 0x87f, -20⟩,
  ⟨95522, .cut 0x47f, -20⟩,
  ⟨441791, .cut 0x3fe, -17⟩,
  ⟨113433, .cut 0x3fd, -16⟩,
  ⟨764179, .cut 0xf, -17⟩,
  ⟨495522, .cut 0x7c, -21⟩
]
theorem checked229 : verifies 85 9 4 12 0x1f03c0e80f0f1a10400 rows229 = true := by decide +kernel

def rows230 : List (Term 13) := [
  ⟨157480, .cut 0xe5f, -16⟩,
  ⟨472441, .cut 0xabf, -16⟩,
  ⟨196850, .cut 0x37f, -18⟩,
  ⟨433071, .cut 0xa01, -13⟩,
  ⟨275591, .cut 0x813, -17⟩,
  ⟨196850, .cut 0x16c, -18⟩,
  ⟨590551, .cut 0x1f, -20⟩
]
theorem checked230 : verifies 85 9 4 12 0x7cb603cf0131a10400 rows230 = true := by decide +kernel

def rows231 : List (Term 13) := [
  ⟨357724, .cut 0x6a0, -15⟩,
  ⟨227642, .cut 0x17f, -21⟩,
  ⟨471545, .cut 0x6fe, -17⟩,
  ⟨894309, .cut 0x4d, -17⟩,
  ⟨439024, .cut 0x3e, -21⟩
]
theorem checked231 : verifies 85 9 4 12 0xf81f09a4d321a10400 rows231 = true := by decide +kernel

def rows232 : List (Term 13) := [
  ⟨416810, .cut 0xb5f, -17⟩,
  ⟨124010, .cut 0x940, -13⟩,
  ⟨277299, .cut 0x37f, -18⟩,
  ⟨368584, .cut 0xb01, -17⟩,
  ⟨36169, .cut 0x9fd, -16⟩,
  ⟨520152, .cut 0x20d, -16⟩,
  ⟨251464, .cut 0x3e, -18⟩,
  ⟨347916, .cut 0x14d, -20⟩
]
theorem checked232 : verifies 85 9 4 12 0x5341f09af0321a10400 rows232 = true := by decide +kernel

def rows233 : List (Term 13) := [
  ⟨131694, .edgesLower, -59⟩,
  ⟨588235, .cut 0x940, -14⟩,
  ⟨245830, .cut 0x57f, -18⟩,
  ⟨280948, .cut 0xd01, -17⟩,
  ⟨105356, .cut 0x9fd, -16⟩,
  ⟨368745, .cut 0xdcd, -19⟩,
  ⟨184372, .cut 0x3e, -18⟩,
  ⟨298507, .cut 0x14d, -20⟩
]
theorem checked233 : verifies 85 9 4 12 0x5341f1e14c321a10400 rows233 = true := by decide +kernel

def rows234 : List (Term 13) := [
  ⟨1250000, .cut 0x780, -16⟩,
  ⟨2500000, .cut 0x1ff, -16⟩,
  ⟨625000, .cut 0x36, -16⟩,
  ⟨625000, .cut 0x55, -16⟩,
  ⟨1250000, .cut 0x78, -16⟩
]
theorem checked234 : verifies 85 9 4 12 0x1e03c0aa360f1e10400 rows234 = true := by decide +kernel

def rows235 : List (Term 13) := [
  ⟨370370, .edgesLower, -59⟩,
  ⟨370370, .cut 0x67f, -16⟩,
  ⟨370370, .cut 0xe80, -16⟩,
  ⟨370370, .cut 0x8ff, -16⟩,
  ⟨370370, .cut 0x17, -16⟩,
  ⟨370370, .cut 0x3a, -16⟩,
  ⟨370370, .cut 0x59, -16⟩,
  ⟨370370, .cut 0x74, -16⟩
]
theorem checked235 : verifies 85 9 4 12 0x1d0360b23a171e10400 rows235 = true := by decide +kernel

def rows236 : List (Term 13) := [
  ⟨606061, .cut 0x6c0, -17⟩,
  ⟨303030, .cut 0x2ff, -18⟩,
  ⟨202020, .cut 0x7fc, -17⟩,
  ⟨707071, .cut 0x7f9, -17⟩,
  ⟨202020, .cut 0x1f, -18⟩,
  ⟨757576, .cut 0xf8, -20⟩
]
theorem checked236 : verifies 85 9 4 12 0x3e07c03f26180c18400 rows236 = true := by decide +kernel

def rows237 : List (Term 13) := [
  ⟨480769, .cut 0x6c0, -16⟩,
  ⟨192308, .cut 0xff, -21⟩,
  ⟨288462, .cut 0x7fc, -17⟩,
  ⟨288462, .cut 0x7f9, -17⟩,
  ⟨288462, .cut 0x1b, -17⟩,
  ⟨288462, .cut 0x1e, -17⟩,
  ⟨192308, .cut 0xf8, -21⟩
]
theorem checked237 : verifies 85 9 4 12 0x3e07c03c1b1c0c18400 rows237 = true := by decide +kernel

def rows238 : List (Term 13) := [
  ⟨469108, .cut 0x780, -15⟩,
  ⟨171625, .cut 0xff, -21⟩,
  ⟨446224, .cut 0x7fc, -16⟩,
  ⟨34325, .cut 0x7f9, -17⟩,
  ⟨400458, .cut 0x1e, -17⟩,
  ⟨446224, .cut 0x1d, -17⟩,
  ⟨354691, .cut 0xf8, -21⟩
]
theorem checked238 : verifies 85 9 4 12 0x3e07c03a1e1c0c18400 rows238 = true := by decide +kernel

def rows239 : List (Term 13) := [
  ⟨601504, .cut 0xa7f, -16⟩,
  ⟨451128, .cut 0x1ff, -18⟩,
  ⟨676692, .cut 0x826, -17⟩,
  ⟨75188, .cut 0x78, -16⟩,
  ⟨451128, .cut 0x5c, -16⟩,
  ⟨150376, .cut 0x3e, -20⟩
]
theorem checked239 : verifies 85 9 4 12 0xf8cc8b878260c18400 rows239 = true := by decide +kernel

end Alpha12MaskChecks
