import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows160 : List (Term 13) := [
  ⟨697211, .cut 0x3bf, -17⟩,
  ⟨717131, .cut 0x780, -18⟩,
  ⟨59761, .cut 0x6ff, -13⟩,
  ⟨438247, .cut 0x303, -17⟩,
  ⟨99602, .cut 0x7e3, -19⟩,
  ⟨637450, .cut 0xf, -16⟩,
  ⟨378486, .cut 0x2a3, -21⟩
]
theorem checked160 : verifies 85 9 4 12 0xa8c5181e5c6c3818000 rows160 = true := by decide +kernel

def rows161 : List (Term 13) := [
  ⟨298507, .cut 0x3bf, -17⟩,
  ⟨746269, .cut 0x780, -18⟩,
  ⟨522388, .cut 0x6ff, -13⟩,
  ⟨74627, .cut 0x303, -17⟩,
  ⟨149254, .cut 0x7e3, -19⟩,
  ⟨298507, .cut 0xfa3, -19⟩,
  ⟨298507, .cut 0x17, -15⟩,
  ⟨298507, .cut 0x2a3, -21⟩
]
theorem checked161 : verifies 85 9 4 12 0xa8c5182e5c6c3818000 rows161 = true := by decide +kernel

def rows162 : List (Term 13) := [
  ⟨56957, .edgesLower, -59⟩,
  ⟨154597, .cut 0x3bf, -17⟩,
  ⟨756713, .cut 0x780, -18⟩,
  ⟨48820, .cut 0x680, -14⟩,
  ⟨602116, .cut 0x6ff, -13⟩,
  ⟨122050, .cut 0x303, -16⟩,
  ⟨431245, .cut 0xfa3, -20⟩,
  ⟨219691, .cut 0x1d, -15⟩,
  ⟨260374, .cut 0x2a3, -20⟩
]
theorem checked162 : verifies 85 9 4 12 0xa8c5183a5c6c3818000 rows162 = true := by decide +kernel

def rows163 : List (Term 13) := [
  ⟨385965, .cut 0xc40, -14⟩,
  ⟨438596, .cut 0x87f, -21⟩,
  ⟨17544, .cut 0xb7f, -13⟩,
  ⟨842105, .cut 0xb00, -13⟩,
  ⟨491228, .cut 0xcfc, -19⟩,
  ⟨701754, .cut 0x6c, -17⟩
]
theorem checked163 : verifies 85 9 4 12 0x21705182e6c6c3818000 rows163 = true := by decide +kernel

def rows164 : List (Term 13) := [
  ⟨408560, .cut 0xc40, -14⟩,
  ⟨544747, .cut 0x87f, -21⟩,
  ⟨739300, .cut 0xd7f, -13⟩,
  ⟨505837, .cut 0xcfc, -19⟩,
  ⟨233463, .cut 0x6c, -17⟩,
  ⟨700389, .cut 0x85c, -22⟩
]
theorem checked164 : verifies 85 9 4 12 0x21705181e746c3818000 rows164 = true := by decide +kernel

def rows165 : List (Term 13) := [
  ⟨843373, .cut 0xabf, -17⟩,
  ⟨60241, .cut 0x9bf, -17⟩,
  ⟨361446, .cut 0x2ff, -18⟩,
  ⟨421687, .cut 0x883, -17⟩,
  ⟨60241, .cut 0x231, -16⟩,
  ⟨963855, .cut 0x33, -16⟩
]
theorem checked165 : verifies 85 9 4 12 0x2cc3e0670e319818000 rows165 = true := by decide +kernel

def rows166 : List (Term 13) := [
  ⟨1384615, .cut 0x63f, -20⟩,
  ⟨615385, .cut 0x1ff, -17⟩,
  ⟨1461538, .cut 0x7, -15⟩,
  ⟨230769, .cut 0x1f, -23⟩
]
theorem checked166 : verifies 85 9 4 12 0xfc0f87038070e38000 rows166 = true := by decide +kernel

def rows167 : List (Term 13) := [
  ⟨1384615, .cut 0x9c0, -18⟩,
  ⟨615385, .cut 0xe00, -14⟩,
  ⟨1461538, .cut 0xff8, -18⟩,
  ⟨230769, .cut 0xfe0, -24⟩
]
theorem checked167 : verifies 85 9 4 12 0x3f000f87038070e38000 rows167 = true := by decide +kernel

def rows168 : List (Term 13) := [
  ⟨1666667, .cut 0x63f, -20⟩,
  ⟨740741, .cut 0x1ff, -17⟩,
  ⟨1851852, .cut 0x7, -14⟩,
  ⟨185185, .cut 0x3f, -26⟩
]
theorem checked168 : verifies 85 9 4 12 0xfc1d87038070e38000 rows168 = true := by decide +kernel

def rows169 : List (Term 13) := [
  ⟨1666667, .cut 0x9c0, -18⟩,
  ⟨740741, .cut 0xe00, -14⟩,
  ⟨1851852, .cut 0xff8, -17⟩,
  ⟨185185, .cut 0xfc0, -26⟩
]
theorem checked169 : verifies 85 9 4 12 0x3f001d87038070e38000 rows169 = true := by decide +kernel

def rows170 : List (Term 13) := [
  ⟨1666667, .cut 0x63f, -20⟩,
  ⟨740741, .cut 0x1ff, -17⟩,
  ⟨1851852, .cut 0x7, -14⟩,
  ⟨185185, .cut 0x3f, -26⟩
]
theorem checked170 : verifies 85 9 4 12 0xfc1f87038070e38000 rows170 = true := by decide +kernel

def rows171 : List (Term 13) := [
  ⟨2222222, .cut 0x9c0, -17⟩,
  ⟨833333, .cut 0x9ff, -14⟩,
  ⟨1944444, .cut 0xff8, -18⟩,
  ⟨277778, .cut 0x607, -20⟩
]
theorem checked171 : verifies 85 9 4 12 0x7e30387038070e38000 rows171 = true := by decide +kernel

def rows172 : List (Term 13) := [
  ⟨1851852, .cut 0x9c0, -17⟩,
  ⟨740741, .cut 0x9ff, -14⟩,
  ⟨1666667, .cut 0xff8, -18⟩,
  ⟨185185, .cut 0x9f8, -26⟩
]
theorem checked172 : verifies 85 9 4 12 0x27e30387038070e38000 rows172 = true := by decide +kernel

def rows173 : List (Term 13) := [
  ⟨810811, .cut 0x3c0, -17⟩,
  ⟨405405, .cut 0x2ff, -16⟩,
  ⟨270270, .cut 0x27, -14⟩,
  ⟨540541, .cut 0xf8, -22⟩
]
theorem checked173 : verifies 85 9 4 12 0x3e05c0f027190e38000 rows173 = true := by decide +kernel

def rows174 : List (Term 13) := [
  ⟨586510, .cut 0xc3f, -20⟩,
  ⟨175953, .cut 0xd3f, -17⟩,
  ⟨674487, .cut 0xe00, -14⟩,
  ⟨263930, .cut 0x27, -16⟩,
  ⟨175953, .cut 0xf87, -18⟩,
  ⟨175953, .cut 0xf47, -18⟩,
  ⟨439883, .cut 0xc07, -23⟩
]
theorem checked174 : verifies 85 9 4 12 0x301c5c0f027190e38000 rows174 = true := by decide +kernel

def rows175 : List (Term 13) := [
  ⟨238095, .cut 0x4c0, -14⟩,
  ⟨1190476, .cut 0xff, -20⟩,
  ⟨714286, .cut 0x7f8, -19⟩,
  ⟨238095, .cut 0x3c, -16⟩,
  ⟨238095, .cut 0xf8, -23⟩
]
theorem checked175 : verifies 85 9 4 12 0x3e07c0782a190e38000 rows175 = true := by decide +kernel

end Alpha12MaskChecks
