import IndependentCoreMask

open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

namespace Alpha12MaskChecks

def rows144 : List (Term 13) := [
  ⟨700000, .cut 0x3bf, -17⟩,
  ⟨300000, .cut 0x47f, -20⟩,
  ⟨700000, .cut 0x5c, -17⟩,
  ⟨600000, .cut 0x2f, -21⟩
]
theorem checked144 : verifies 85 9 4 12 0xbc1d84e5c1c3818000 rows144 = true := by decide +kernel

def rows145 : List (Term 13) := [
  ⟨112360, .edgesLower, -59⟩,
  ⟨786517, .cut 0x3bf, -17⟩,
  ⟨561798, .cut 0x47f, -20⟩,
  ⟨1011236, .cut 0x5c, -17⟩,
  ⟨674157, .cut 0x3b, -21⟩
]
theorem checked145 : verifies 85 9 4 12 0xec1d84e5c1c3818000 rows145 = true := by decide +kernel

def rows146 : List (Term 13) := [
  ⟨357143, .cut 0x3bf, -17⟩,
  ⟨476190, .cut 0x47f, -20⟩,
  ⟨59524, .cut 0x3ff, -14⟩,
  ⟨654762, .cut 0x5c, -18⟩,
  ⟨535714, .cut 0x3d, -22⟩
]
theorem checked146 : verifies 85 9 4 12 0xf41d84e5c1c3818000 rows146 = true := by decide +kernel

def rows147 : List (Term 13) := [
  ⟨818182, .cut 0xe80, -18⟩,
  ⟨1363636, .cut 0xcff, -13⟩,
  ⟨1000000, .cut 0xc03, -16⟩,
  ⟨545455, .cut 0x3c, -15⟩,
  ⟨636364, .cut 0xfa3, -21⟩
]
theorem checked147 : verifies 85 9 4 12 0x128cae0b83c233818000 rows147 = true := by decide +kernel

def rows148 : List (Term 13) := [
  ⟨833333, .cut 0x6bf, -17⟩,
  ⟨1250000, .cut 0x17f, -21⟩,
  ⟨833333, .cut 0x603, -16⟩,
  ⟨1250000, .cut 0x5c, -17⟩
]
theorem checked148 : verifies 85 9 4 12 0xfc138b85c233818000 rows148 = true := by decide +kernel

def rows149 : List (Term 13) := [
  ⟨735294, .cut 0x6bf, -17⟩,
  ⟨441176, .cut 0x17f, -21⟩,
  ⟨220588, .cut 0x603, -16⟩,
  ⟨735294, .cut 0x5c, -17⟩,
  ⟨441176, .cut 0x2f, -21⟩
]
theorem checked149 : verifies 85 9 4 12 0xbc178b85c233818000 rows149 = true := by decide +kernel

def rows150 : List (Term 13) := [
  ⟨727273, .cut 0x6bf, -17⟩,
  ⟨1818182, .cut 0x680, -15⟩,
  ⟨1636364, .cut 0xfa3, -19⟩,
  ⟨181818, .cut 0x6a3, -26⟩
]
theorem checked150 : verifies 85 9 4 12 0x1a8c518b85c233818000 rows150 = true := by decide +kernel

def rows151 : List (Term 13) := [
  ⟨727273, .cut 0x940, -14⟩,
  ⟨1818182, .cut 0x97f, -18⟩,
  ⟨1636364, .cut 0x5c, -17⟩,
  ⟨181818, .cut 0x95c, -26⟩
]
theorem checked151 : verifies 85 9 4 12 0x2570518b85c233818000 rows151 = true := by decide +kernel

def rows152 : List (Term 13) := [
  ⟨933333, .cut 0x97f, -18⟩,
  ⟨933333, .cut 0xb00, -13⟩,
  ⟨666667, .cut 0x5c, -16⟩,
  ⟨200000, .cut 0xf5c, -19⟩,
  ⟨200000, .cut 0x95c, -25⟩
]
theorem checked152 : verifies 85 9 4 12 0x2570518b86c233818000 rows152 = true := by decide +kernel

def rows153 : List (Term 13) := [
  ⟨1724138, .cut 0xabf, -17⟩,
  ⟨344828, .cut 0x17f, -21⟩,
  ⟨689655, .cut 0x223, -15⟩,
  ⟨344828, .cut 0x11c, -17⟩,
  ⟨689655, .cut 0x27, -16⟩
]
theorem checked153 : verifies 85 9 4 12 0xfc2e04f1c233818000 rows153 = true := by decide +kernel

def rows154 : List (Term 13) := [
  ⟨476190, .cut 0x57f, -18⟩,
  ⟨476190, .cut 0xd00, -14⟩,
  ⟨476190, .cut 0x55c, -25⟩
]
theorem checked154 : verifies 85 9 4 12 0x1570361471c233818000 rows154 = true := by decide +kernel

def rows155 : List (Term 13) := [
  ⟨384615, .cut 0x6bf, -17⟩,
  ⟨769231, .cut 0x780, -18⟩,
  ⟨384615, .cut 0xfa3, -20⟩,
  ⟨384615, .cut 0x6a3, -25⟩
]
theorem checked155 : verifies 85 9 4 12 0x1a8c518b85c253818000 rows155 = true := by decide +kernel

def rows156 : List (Term 13) := [
  ⟨223881, .cut 0x640, -14⟩,
  ⟨597015, .cut 0x67f, -18⟩,
  ⟨373134, .cut 0xc80, -14⟩,
  ⟨373134, .cut 0xcff, -14⟩,
  ⟨447761, .cut 0x25c, -20⟩,
  ⟨447761, .cut 0x46c, -20⟩
]
theorem checked156 : verifies 85 9 4 12 0x11b12e226a32c3818000 rows156 = true := by decide +kernel

def rows157 : List (Term 13) := [
  ⟨737952, .cut 0x3bf, -17⟩,
  ⟨180723, .cut 0x87f, -20⟩,
  ⟨180723, .cut 0x47f, -20⟩,
  ⟨135542, .cut 0x303, -16⟩,
  ⟨692771, .cut 0x5c, -17⟩,
  ⟨496988, .cut 0x2f, -21⟩
]
theorem checked157 : verifies 85 9 4 12 0xbc1584e5c5c3818000 rows157 = true := by decide +kernel

def rows158 : List (Term 13) := [
  ⟨806452, .cut 0x3bf, -17⟩,
  ⟨483871, .cut 0x87f, -20⟩,
  ⟨241935, .cut 0x303, -16⟩,
  ⟨806452, .cut 0x5c, -17⟩,
  ⟨483871, .cut 0x37, -20⟩
]
theorem checked158 : verifies 85 9 4 12 0xdc1584e5c5c3818000 rows158 = true := by decide +kernel

def rows159 : List (Term 13) := [
  ⟨800000, .cut 0x3bf, -17⟩,
  ⟨800000, .cut 0x780, -18⟩,
  ⟨514286, .cut 0xfa3, -19⟩,
  ⟨171429, .cut 0x27, -15⟩,
  ⟨514286, .cut 0x323, -21⟩
]
theorem checked159 : verifies 85 9 4 12 0xc8c5184e5c5c3818000 rows159 = true := by decide +kernel

end Alpha12MaskChecks
