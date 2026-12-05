import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows144 : List (Term 13) := [
  ⟨1111111, .cut 0x980, -14⟩,
  ⟨370370, .cut 0x9ef, -18⟩,
  ⟨1111111, .cut 0xbf9, -17⟩,
  ⟨370370, .cut 0x9f1, -24⟩
]
theorem checked144 : verifies 85 9 4 12 0x2787071c2610e0c84200 rows144 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows145 : List (Term 13) := [
  ⟨476190, .cut 0x600, -10⟩,
  ⟨238095, .cut 0xaff, -14⟩,
  ⟨476190, .cut 0xa88, -18⟩,
  ⟨476190, .cut 0xb8f, -22⟩
]
theorem checked145 : verifies 85 9 4 12 0x283a3810f6116e042200 rows145 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows146 : List (Term 13) := [
  ⟨117793, .cut 0xcff, -13⟩,
  ⟨334780, .cut 0xf3f, -13⟩,
  ⟨179789, .cut 0xe80, -18⟩,
  ⟨836950, .cut 0xcc0, -18⟩,
  ⟨973342, .cut 0x3c, -15⟩,
  ⟨291383, .cut 0xec7, -21⟩,
  ⟨61996, .cut 0xc07, -19⟩
]
theorem checked146 : verifies 85 9 4 12 0x301c9c2704b0379a0000 rows146 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows147 : List (Term 13) := [
  ⟨526316, .cut 0xcff, -13⟩,
  ⟨83102, .cut 0xebf, -13⟩,
  ⟨664820, .cut 0xe80, -18⟩,
  ⟨221607, .cut 0xcc0, -18⟩,
  ⟨277008, .cut 0x3a, -15⟩,
  ⟨193906, .cut 0xec7, -21⟩,
  ⟨498615, .cut 0xc07, -19⟩
]
theorem checked147 : verifies 85 9 4 12 0x301c9c2704b0575a0000 rows147 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows148 : List (Term 13) := [
  ⟨810811, .cut 0xd7f, -13⟩,
  ⟨810811, .cut 0xcc0, -18⟩,
  ⟨270270, .cut 0x39, -15⟩,
  ⟨540541, .cut 0xec7, -21⟩,
  ⟨270270, .cut 0xc07, -19⟩
]
theorem checked148 : verifies 85 9 4 12 0x301d1c270074673c0000 rows148 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows149 : List (Term 13) := [
  ⟨415020, .cut 0xe00, -14⟩,
  ⟨415020, .cut 0xd3f, -17⟩,
  ⟨652174, .cut 0xd80, -18⟩,
  ⟨217391, .cut 0x39, -15⟩,
  ⟨335968, .cut 0xf8b, -20⟩,
  ⟨454545, .cut 0xc0b, -20⟩
]
theorem checked149 : verifies 85 9 4 12 0x302c3a0e90e317250000 rows149 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows150 : List (Term 13) := [
  ⟨454545, .cut 0xe00, -14⟩,
  ⟨454545, .cut 0xc88, -18⟩,
  ⟨909091, .cut 0xf8b, -20⟩,
  ⟨227273, .cut 0xc0b, -20⟩
]
theorem checked150 : verifies 85 9 4 12 0x302c3a2c88713e042200 rows150 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows151 : List (Term 13) := [
  ⟨102828, .edgesLower, -59⟩,
  ⟨128535, .cut 0xcff, -13⟩,
  ⟨308483, .cut 0xd00, -14⟩,
  ⟨334190, .cut 0xc88, -18⟩,
  ⟨257069, .cut 0xb08, -17⟩,
  ⟨51414, .cut 0xdcb, -20⟩,
  ⟨616967, .cut 0xf8b, -20⟩,
  ⟨437018, .cut 0xc0b, -20⟩
]
theorem checked151 : verifies 85 9 4 12 0x302c3a46843c66242200 rows151 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows152 : List (Term 13) := [
  ⟨625000, .cut 0xc88, -18⟩,
  ⟨156250, .cut 0xd08, -18⟩,
  ⟨703125, .cut 0xf8b, -20⟩,
  ⟨312500, .cut 0xc0b, -20⟩
]
theorem checked152 : verifies 85 9 4 12 0x302c3a4c813c36842200 rows152 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows153 : List (Term 13) := [
  ⟨571429, .cut 0xb00, -13⟩,
  ⟨714286, .cut 0xc88, -18⟩,
  ⟨571429, .cut 0xd8f, -21⟩,
  ⟨428571, .cut 0xf8b, -20⟩
]
theorem checked153 : verifies 85 9 4 12 0x302c3a4e00787e042200 rows153 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows154 : List (Term 13) := [
  ⟨212766, .cut 0xcff, -13⟩,
  ⟨425532, .cut 0xc88, -18⟩,
  ⟨425532, .cut 0xd08, -18⟩,
  ⟨425532, .cut 0xd8f, -21⟩,
  ⟨425532, .cut 0xf8b, -20⟩
]
theorem checked154 : verifies 85 9 4 12 0x302c3a4e007c36842200 rows154 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows155 : List (Term 13) := [
  ⟨763359, .cut 0xd3f, -17⟩,
  ⟨763359, .cut 0xd40, -18⟩,
  ⟨229008, .cut 0x3a, -15⟩,
  ⟨458015, .cut 0xf4b, -20⟩,
  ⟨458015, .cut 0xc0b, -20⟩
]
theorem checked155 : verifies 85 9 4 12 0x302c5a1690b3413d0000 rows155 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows156 : List (Term 13) := [
  ⟨427350, .cut 0xcff, -13⟩,
  ⟨170940, .cut 0xe3f, -17⟩,
  ⟨256410, .cut 0xe40, -18⟩,
  ⟨598291, .cut 0xcc0, -18⟩,
  ⟨170940, .cut 0x3a, -15⟩,
  ⟨170940, .cut 0xecb, -20⟩,
  ⟨598291, .cut 0xc0b, -20⟩
]
theorem checked156 : verifies 85 9 4 12 0x302c9a268930959d0000 rows156 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows157 : List (Term 13) := [
  ⟨1111111, .cut 0xc88, -18⟩,
  ⟨1111111, .cut 0x74, -15⟩
]
theorem checked157 : verifies 85 9 4 12 0x302caa4684323e842200 rows157 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows158 : List (Term 13) := [
  ⟨512821, .cut 0xcff, -14⟩,
  ⟨769231, .cut 0xe10, -18⟩,
  ⟨512821, .cut 0xf17, -21⟩,
  ⟨256410, .cut 0xc17, -23⟩
]
theorem checked158 : verifies 85 9 4 12 0x305c742d0e1070c84200 rows158 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows159 : List (Term 13) := [
  ⟨52083, .cut 0xc04, -14⟩,
  ⟨468750, .cut 0xe9f, -17⟩,
  ⟨989583, .cut 0xd9f, -17⟩,
  ⟨1510417, .cut 0x9c, -16⟩,
  ⟨520833, .cut 0xc90, -18⟩,
  ⟨156250, .cut 0xc1c, -22⟩
]
theorem checked159 : verifies 85 9 4 12 0x307181e069088c0e7004 rows159 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
