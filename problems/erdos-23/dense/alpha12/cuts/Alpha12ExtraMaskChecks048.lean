import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows48 : List (Term 13) := [
  ⟨322581, .edgesLower, -59⟩,
  ⟨322581, .cut 0x3ff, -15⟩,
  ⟨322581, .cut 0x528, -16⟩,
  ⟨322581, .cut 0x2df, -23⟩,
  ⟨322581, .cut 0x2d1, -20⟩,
  ⟨322581, .cut 0x21b, -18⟩
]
theorem checked48 : verifies 85 9 4 12 0x86d0bda320c25124020 rows48 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows49 : List (Term 13) := [
  ⟨319149, .edgesLower, -59⟩,
  ⟨531915, .cut 0x3ff, -15⟩,
  ⟨212766, .cut 0x524, -16⟩,
  ⟨531915, .cut 0x2df, -23⟩,
  ⟨531915, .cut 0x2d1, -20⟩,
  ⟨585106, .cut 0x21b, -18⟩
]
theorem checked49 : verifies 85 9 4 12 0x86d0dda320c24924020 rows49 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows50 : List (Term 13) := [
  ⟨459770, .edgesLower, -59⟩,
  ⟨574713, .cut 0x3fd, -18⟩,
  ⟨114943, .cut 0x582, -16⟩,
  ⟨574713, .cut 0x27f, -23⟩,
  ⟨287356, .cut 0x271, -20⟩,
  ⟨459770, .cut 0x21d, -18⟩
]
theorem checked50 : verifies 85 9 4 12 0x8750ece38068c810880 rows50 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows51 : List (Term 13) := [
  ⟨131926, .edgesLower, -59⟩,
  ⟨554090, .cut 0x3bf, -19⟩,
  ⟨79156, .cut 0x3a0, -16⟩,
  ⟨501319, .cut 0x3ef, -19⟩,
  ⟨52770, .cut 0x1ac, -19⟩,
  ⟨817942, .cut 0x22d, -18⟩
]
theorem checked51 : verifies 85 9 4 12 0x8b516b581252a44c000 rows51 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows52 : List (Term 13) := [
  ⟨769231, .cut 0x3ff, -15⟩,
  ⟨329670, .cut 0x3c0, -17⟩,
  ⟨219780, .cut 0x434, -16⟩,
  ⟨109890, .cut 0x3cf, -23⟩,
  ⟨549451, .cut 0x247, -18⟩,
  ⟨329670, .cut 0x24b, -18⟩
]
theorem checked52 : verifies 85 9 4 12 0x92d23f0630386980020 rows52 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows53 : List (Term 13) := [
  ⟨853659, .cut 0x3ff, -15⟩,
  ⟨243902, .cut 0x3c0, -17⟩,
  ⟨365854, .cut 0x3cf, -23⟩,
  ⟨1097561, .cut 0x24b, -18⟩
]
theorem checked53 : verifies 85 9 4 12 0x92d25f0630346980020 rows53 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows54 : List (Term 13) := [
  ⟨650000, .cut 0x3ef, -18⟩,
  ⟨700000, .cut 0x390, -17⟩,
  ⟨600000, .cut 0xc49, -20⟩,
  ⟨250000, .cut 0x326, -20⟩
]
theorem checked54 : verifies 85 9 4 12 0xa98d364c49499084040 rows54 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows55 : List (Term 13) := [
  ⟨976744, .cut 0x380, -14⟩,
  ⟨23256, .cut 0x62, -11⟩,
  ⟨790698, .cut 0x3ef, -18⟩,
  ⟨813953, .cut 0xc0e, -19⟩,
  ⟨232558, .cut 0x361, -21⟩
]
theorem checked55 : verifies 85 9 4 12 0xb84f0ec20e0e1884080 rows55 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows56 : List (Term 13) := [
  ⟨853659, .cut 0x3ff, -15⟩,
  ⟨243902, .cut 0x360, -17⟩,
  ⟨365854, .cut 0x36f, -23⟩,
  ⟨1097561, .cut 0x30b, -18⟩
]
theorem checked56 : verifies 85 9 4 12 0xc2d85cc69014d0a5000 rows56 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows57 : List (Term 13) := [
  ⟨147059, .cut 0x7ff, -11⟩,
  ⟨735294, .cut 0x7f3, -17⟩,
  ⟨588235, .cut 0x33f, -24⟩,
  ⟨147059, .cut 0x32c, -20⟩
]
theorem checked57 : verifies 85 9 4 12 0xccd89e58c0c05120300 rows57 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows58 : List (Term 13) := [
  ⟨1019108, .cut 0xc20, -14⟩,
  ⟨318471, .cut 0xf3f, -13⟩,
  ⟨382166, .cut 0xc18, -16⟩,
  ⟨828025, .cut 0x343, -20⟩,
  ⟨509554, .cut 0x338, -20⟩
]
theorem checked58 : verifies 85 9 4 12 0xce1a1e86848430c1c00 rows58 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows59 : List (Term 13) := [
  ⟨57471, .cut 0x442, -12⟩,
  ⟨344828, .cut 0x777, -17⟩,
  ⟨172414, .cut 0x470, -16⟩,
  ⟨862069, .cut 0x38c, -20⟩,
  ⟨689655, .cut 0x361, -21⟩
]
theorem checked59 : verifies 85 9 4 12 0xd85b0f181212e02200c rows59 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows60 : List (Term 13) := [
  ⟨388889, .cut 0x7fe, -13⟩,
  ⟨111111, .cut 0x380, -14⟩,
  ⟨166667, .cut 0x76f, -17⟩,
  ⟨166667, .cut 0x3f3, -21⟩,
  ⟨777778, .cut 0x391, -20⟩,
  ⟨833333, .cut 0x362, -21⟩
]
theorem checked60 : verifies 85 9 4 12 0xd89b17220c0cd084003 rows60 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows61 : List (Term 13) := [
  ⟨621469, .cut 0x76f, -17⟩,
  ⟨169492, .cut 0x3f9, -21⟩,
  ⟨734463, .cut 0x391, -20⟩,
  ⟨847458, .cut 0x368, -21⟩
]
theorem checked61 : verifies 85 9 4 12 0xda1b47220606d084003 rows61 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows62 : List (Term 13) := [
  ⟨606061, .cut 0x700, -15⟩,
  ⟨303030, .cut 0x77f, -14⟩,
  ⟨606061, .cut 0x76f, -17⟩,
  ⟨909091, .cut 0x668, -21⟩
]
theorem checked62 : verifies 85 9 4 12 0xda33410e0717d084000 rows62 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows63 : List (Term 13) := [
  ⟨333333, .cut 0x77b, -17⟩,
  ⟨333333, .cut 0x777, -17⟩,
  ⟨166667, .cut 0x470, -16⟩,
  ⟨166667, .cut 0x3fc, -21⟩,
  ⟨500000, .cut 0x38c, -20⟩,
  ⟨500000, .cut 0x370, -21⟩
]
theorem checked63 : verifies 85 9 4 12 0xdc1b87180303e041012 rows63 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
