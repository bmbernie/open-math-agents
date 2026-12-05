import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows176 : List (Term 13) := [
  ⟨721649, .cut 0x6bf, -17⟩,
  ⟨721649, .cut 0x6c0, -17⟩,
  ⟨618557, .cut 0x7c7, -21⟩,
  ⟨309278, .cut 0x607, -19⟩
]
theorem checked176 : verifies 85 9 4 12 0x181e43871380771e0000 rows176 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows177 : List (Term 13) := [
  ⟨416667, .cut 0x777, -17⟩,
  ⟨833333, .cut 0x708, -17⟩,
  ⟨416667, .cut 0x7b9, -20⟩,
  ⟨416667, .cut 0x731, -25⟩
]
theorem checked177 : verifies 85 9 4 12 0x1cc59898c46466242200 rows177 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows178 : List (Term 13) := [
  ⟨714286, .cut 0x9df, -17⟩,
  ⟨1607143, .cut 0xe3f, -17⟩,
  ⟨1785714, .cut 0x838, -17⟩,
  ⟨178571, .cut 0x83f, -25⟩
]
theorem checked178 : verifies 85 9 4 12 0x207fe000e073871c1000 rows178 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows179 : List (Term 13) := [
  ⟨1014493, .cut 0xb7b, -17⟩,
  ⟨2028986, .cut 0xb04, -17⟩,
  ⟨217391, .cut 0x819, -16⟩,
  ⟨1739130, .cut 0xf9d, -16⟩,
  ⟨217391, .cut 0xb19, -24⟩
]
theorem checked179 : verifies 85 9 4 12 0x2c667103262623221120 rows179 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
