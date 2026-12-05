import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows128 : List (Term 13) := [
  ⟨1473684, .cut 0x37f, -18⟩,
  ⟨105263, .cut 0x7f8, -19⟩,
  ⟨105263, .cut 0x6c, -16⟩,
  ⟨842105, .cut 0x178, -21⟩
]
theorem checked128 : verifies 85 9 4 12 0x5e0bc0d8a3073818000 rows128 = true := by decide +kernel

def rows129 : List (Term 13) := [
  ⟨398078, .cut 0x340, -14⟩,
  ⟨219629, .cut 0xe7f, -13⟩,
  ⟨253946, .cut 0x37f, -18⟩,
  ⟨494166, .cut 0xe00, -14⟩,
  ⟨164722, .cut 0x3fc, -20⟩,
  ⟨404942, .cut 0x178, -20⟩,
  ⟨185312, .cut 0x25c, -21⟩
]
theorem checked129 : verifies 85 9 4 12 0x970bc0f0a3073818000 rows129 = true := by decide +kernel

def rows130 : List (Term 13) := [
  ⟨133333, .cut 0x9bf, -17⟩,
  ⟨1200000, .cut 0x67f, -18⟩,
  ⟨1066667, .cut 0x41c, -17⟩,
  ⟨800000, .cut 0x1f, -20⟩
]
theorem checked130 : verifies 85 9 4 12 0x7d3c346071c3818000 rows130 = true := by decide +kernel

def rows131 : List (Term 13) := [
  ⟨225989, .cut 0x9bf, -17⟩,
  ⟨593220, .cut 0x980, -15⟩,
  ⟨734463, .cut 0x3ff, -15⟩,
  ⟨310734, .cut 0xbe3, -19⟩,
  ⟨84746, .cut 0x807, -16⟩,
  ⟨451977, .cut 0x1a3, -21⟩
]
theorem checked131 : verifies 85 9 4 12 0x68d3c346071c3818000 rows131 = true := by decide +kernel

def rows132 : List (Term 13) := [
  ⟨937500, .cut 0x47f, -20⟩,
  ⟨625000, .cut 0x3ff, -15⟩,
  ⟨1250000, .cut 0x1c, -15⟩,
  ⟨312500, .cut 0x3f, -26⟩
]
theorem checked132 : verifies 85 9 4 12 0xfc1d84e1c1c3818000 rows132 = true := by decide +kernel

def rows133 : List (Term 13) := [
  ⟨543478, .cut 0x5bf, -17⟩,
  ⟨489130, .cut 0x27f, -21⟩,
  ⟨869565, .cut 0x5c, -17⟩,
  ⟨326087, .cut 0x2f, -21⟩,
  ⟨163043, .cut 0x3f, -25⟩
]
theorem checked133 : verifies 85 9 4 12 0xfc178b8231c3818000 rows133 = true := by decide +kernel

def rows134 : List (Term 13) := [
  ⟨1333333, .cut 0x580, -15⟩,
  ⟨666667, .cut 0x5ff, -14⟩,
  ⟨1000000, .cut 0x7e3, -20⟩,
  ⟨333333, .cut 0x5a3, -26⟩
]
theorem checked134 : verifies 85 9 4 12 0x168cd18b8231c3818000 rows134 = true := by decide +kernel

def rows135 : List (Term 13) := [
  ⟨1250000, .cut 0xd80, -18⟩,
  ⟨833333, .cut 0xdff, -10⟩,
  ⟨833333, .cut 0xfe3, -18⟩,
  ⟨416667, .cut 0xfa3, -22⟩
]
theorem checked135 : verifies 85 9 4 12 0x168d2e0b8231c3818000 rows135 = true := by decide +kernel

def rows136 : List (Term 13) := [
  ⟨1250000, .cut 0xd80, -18⟩,
  ⟨833333, .cut 0xdff, -10⟩,
  ⟨1041667, .cut 0xfe3, -18⟩,
  ⟨208333, .cut 0xda3, -26⟩
]
theorem checked136 : verifies 85 9 4 12 0x268d2e0b8231c3818000 rows136 = true := by decide +kernel

def rows137 : List (Term 13) := [
  ⟨752212, .cut 0xa7f, -18⟩,
  ⟨884956, .cut 0xe00, -14⟩,
  ⟨221239, .cut 0xbfc, -16⟩,
  ⟨442478, .cut 0x81c, -17⟩,
  ⟨88496, .cut 0xfdc, -15⟩,
  ⟨353982, .cut 0xa5c, -25⟩
]
theorem checked137 : verifies 85 9 4 12 0x2970d18d8231c3818000 rows137 = true := by decide +kernel

def rows138 : List (Term 13) := [
  ⟨674847, .cut 0xe7f, -15⟩,
  ⟨1226994, .cut 0xe00, -14⟩,
  ⟨184049, .cut 0xffc, -14⟩,
  ⟨1104294, .cut 0xf5c, -22⟩
]
theorem checked138 : verifies 85 9 4 12 0x1970d1946231c3818000 rows138 = true := by decide +kernel

def rows139 : List (Term 13) := [
  ⟨416667, .cut 0x640, -14⟩,
  ⟨250000, .cut 0x67f, -18⟩,
  ⟨1250000, .cut 0x600, -10⟩,
  ⟨1000000, .cut 0x7fc, -17⟩,
  ⟨583333, .cut 0x65c, -26⟩
]
theorem checked139 : verifies 85 9 4 12 0x19712e146231c3818000 rows139 = true := by decide +kernel

def rows140 : List (Term 13) := [
  ⟨500000, .cut 0x980, -15⟩,
  ⟨1250000, .cut 0x9ff, -14⟩,
  ⟨750000, .cut 0x803, -14⟩,
  ⟨750000, .cut 0x9a3, -26⟩
]
theorem checked140 : verifies 85 9 4 12 0x268d2e146231c3818000 rows140 = true := by decide +kernel

def rows141 : List (Term 13) := [
  ⟨900000, .cut 0x67f, -18⟩,
  ⟨1000000, .cut 0x9ff, -14⟩,
  ⟨300000, .cut 0x7fc, -16⟩,
  ⟨600000, .cut 0x41c, -17⟩,
  ⟨400000, .cut 0x25c, -20⟩
]
theorem checked141 : verifies 85 9 4 12 0x1f12e346231c3818000 rows141 = true := by decide +kernel

def rows142 : List (Term 13) := [
  ⟨434783, .cut 0x3bf, -17⟩,
  ⟨434783, .cut 0xc7f, -16⟩,
  ⟨1086957, .cut 0x5c, -17⟩,
  ⟨652174, .cut 0x3f, -25⟩
]
theorem checked142 : verifies 85 9 4 12 0xfc1584e5c1c3818000 rows142 = true := by decide +kernel

def rows143 : List (Term 13) := [
  ⟨393701, .cut 0x3bf, -17⟩,
  ⟨472441, .cut 0x47f, -20⟩,
  ⟨629921, .cut 0x5c, -18⟩,
  ⟨472441, .cut 0x1f, -23⟩
]
theorem checked143 : verifies 85 9 4 12 0x7c1d84e5c1c3818000 rows143 = true := by decide +kernel

end Alpha12MaskChecks
