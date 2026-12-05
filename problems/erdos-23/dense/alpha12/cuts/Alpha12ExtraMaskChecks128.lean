import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows128 : List (Term 13) := [
  ⟨1304348, .cut 0x7ff, -11⟩,
  ⟨434783, .cut 0x640, -14⟩,
  ⟨869565, .cut 0x671, -24⟩
]
theorem checked128 : verifies 85 9 4 12 0x19c718a150a44f011100 rows128 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows129 : List (Term 13) := [
  ⟨769231, .cut 0x6ff, -15⟩,
  ⟨256410, .cut 0xb0, -12⟩,
  ⟨769231, .cut 0x648, -17⟩,
  ⟨769231, .cut 0x672, -25⟩
]
theorem checked129 : verifies 85 9 4 12 0x19cb1910a85729022200 rows129 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows130 : List (Term 13) := [
  ⟨500000, .cut 0x608, -14⟩,
  ⟨750000, .cut 0x6ef, -18⟩,
  ⟨750000, .cut 0x6e0, -22⟩
]
theorem checked130 : verifies 85 9 4 12 0x1b837020c07e02084238 rows130 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows131 : List (Term 13) := [
  ⟨597015, .cut 0x688, -17⟩,
  ⟨37313, .cut 0x164, -16⟩,
  ⟨522388, .cut 0x767, -20⟩,
  ⟨447761, .cut 0x7b9, -20⟩,
  ⟨223881, .cut 0x721, -22⟩
]
theorem checked131 : verifies 85 9 4 12 0x1c879088c4698c844050 rows131 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows132 : List (Term 13) := [
  ⟨699153, .cut 0xf0, -16⟩,
  ⟨243644, .cut 0x7f5, -17⟩,
  ⟨391949, .cut 0x7f3, -17⟩,
  ⟨561441, .cut 0x60a, -17⟩,
  ⟨74153, .cut 0x60c, -17⟩,
  ⟨42373, .cut 0x73e, -20⟩,
  ⟨381356, .cut 0x730, -22⟩
]
theorem checked132 : verifies 85 9 4 12 0x1cc398182c1061853280 rows132 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows133 : List (Term 13) := [
  ⟨584989, .cut 0xf0, -16⟩,
  ⟨684327, .cut 0x7f5, -17⟩,
  ⟨794702, .cut 0x60c, -17⟩,
  ⟨132450, .cut 0x73e, -20⟩,
  ⟨596026, .cut 0x730, -22⟩
]
theorem checked133 : verifies 85 9 4 12 0x1cc398182c1061862a80 rows133 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows134 : List (Term 13) := [
  ⟨71575, .cut 0x77f, -14⟩,
  ⟨429448, .cut 0x680, -14⟩,
  ⟨327198, .cut 0x160, -13⟩,
  ⟨429448, .cut 0x618, -16⟩,
  ⟨644172, .cut 0x767, -20⟩,
  ⟨541922, .cut 0x7da, -20⟩,
  ⟨40900, .cut 0x742, -22⟩
]
theorem checked134 : verifies 85 9 4 12 0x1d0ba104a25988c86008 rows134 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows135 : List (Term 13) := [
  ⟨232558, .edgesLower, -59⟩,
  ⟨581395, .cut 0x7ff, -10⟩,
  ⟨116279, .cut 0x186, -16⟩,
  ⟨116279, .cut 0x286, -16⟩,
  ⟨697674, .cut 0x7e7, -18⟩,
  ⟨581395, .cut 0x79f, -18⟩,
  ⟨1395349, .cut 0x781, -18⟩
]
theorem checked135 : verifies 85 9 4 12 0x1e07c08c0502830319b0 rows135 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows136 : List (Term 13) := [
  ⟨2500000, .cut 0x7ff, -10⟩,
  ⟨2500000, .cut 0x781, -18⟩
]
theorem checked136 : verifies 85 9 4 12 0x1e07c08c0601830319b0 rows136 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows137 : List (Term 13) := [
  ⟨491453, .cut 0x608, -14⟩,
  ⟨64103, .cut 0x610, -14⟩,
  ⟨192308, .cut 0x7b7, -18⟩,
  ⟨320513, .cut 0x7af, -18⟩,
  ⟨256410, .cut 0x7b9, -20⟩,
  ⟨427350, .cut 0x7a0, -22⟩
]
theorem checked137 : verifies 85 9 4 12 0x1e83d008c0750a102318 rows137 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows138 : List (Term 13) := [
  ⟨468750, .cut 0x620, -14⟩,
  ⟨937500, .cut 0x1c4, -18⟩,
  ⟨625000, .cut 0x7c7, -20⟩,
  ⟨312500, .cut 0x7c0, -25⟩
]
theorem checked138 : verifies 85 9 4 12 0x1f03e000e073871c1000 rows138 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows139 : List (Term 13) := [
  ⟨1562500, .cut 0x620, -14⟩,
  ⟨1406250, .cut 0x7f9, -18⟩,
  ⟨156250, .cut 0x7e7, -18⟩,
  ⟨625000, .cut 0x7e0, -26⟩
]
theorem checked139 : verifies 85 9 4 12 0x1f83f000e071830c1800 rows139 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows140 : List (Term 13) := [
  ⟨92593, .cut 0xefb, -12⟩,
  ⟨18519, .cut 0xe3f, -17⟩,
  ⟨277778, .cut 0x838, -17⟩,
  ⟨518519, .cut 0x60a, -17⟩,
  ⟨518519, .cut 0x93f, -23⟩,
  ⟨277778, .cut 0x83a, -20⟩
]
theorem checked140 : verifies 85 9 4 12 0x20eb6024b150a71c0004 rows140 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows141 : List (Term 13) := [
  ⟨714286, .cut 0xbbd, -17⟩,
  ⟨952381, .cut 0xc7f, -18⟩,
  ⟨1190476, .cut 0xc30, -17⟩,
  ⟨238095, .cut 0x18c, -16⟩,
  ⟨238095, .cut 0xc3f, -22⟩
]
theorem checked141 : verifies 85 9 4 12 0x20f5e031832306068014 rows141 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows142 : List (Term 13) := [
  ⟨76923, .cut 0xf5b, -16⟩,
  ⟨615385, .cut 0x642, -17⟩,
  ⟨461538, .cut 0x8df, -23⟩,
  ⟨307692, .cut 0x85a, -20⟩
]
theorem checked142 : verifies 85 9 4 12 0x216b9012a8d1a8526000 rows142 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows143 : List (Term 13) := [
  ⟨156250, .cut 0xe7f, -15⟩,
  ⟨1406250, .cut 0x9ff, -15⟩,
  ⟨1562500, .cut 0x868, -17⟩,
  ⟨625000, .cut 0x86f, -26⟩
]
theorem checked143 : verifies 85 9 4 12 0x21bfc80d068070e84000 rows143 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
