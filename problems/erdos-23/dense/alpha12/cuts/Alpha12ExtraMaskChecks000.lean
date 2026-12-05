import IndependentCoreFastMasks

namespace Alpha12ExtraMaskChecks
open N5Reduction.IndependentCoreMask
set_option maxRecDepth 15000
set_option maxHeartbeats 0

def rows0 : List (Term 13) := [
  ⟨555556, .cut 0x4ff, -17⟩,
  ⟨1666667, .cut 0xb9f, -17⟩,
  ⟨555556, .cut 0x819, -15⟩,
  ⟨555556, .cut 0x99, -15⟩,
  ⟨555556, .cut 0x486, -16⟩
]
theorem checked0 : verifies 85 9 4 12 0x7c53630868680ce400 rows0 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows1 : List (Term 13) := [
  ⟨249169, .cut 0xcff, -13⟩,
  ⟨697674, .cut 0x3ff, -15⟩,
  ⟨166113, .cut 0xf1f, -17⟩,
  ⟨398671, .cut 0xc18, -18⟩,
  ⟨282392, .cut 0xc21, -17⟩,
  ⟨232558, .cut 0x3c4, -19⟩,
  ⟨299003, .cut 0x1c6, -18⟩
]
theorem checked1 : verifies 85 9 4 12 0x7ce3788232130c6000 rows1 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows2 : List (Term 13) := [
  ⟨435040, .cut 0xcff, -13⟩,
  ⟨287067, .cut 0x3df, -19⟩,
  ⟨118378, .cut 0xd8, -16⟩,
  ⟨414324, .cut 0xc24, -17⟩,
  ⟨56230, .cut 0xc03, -16⟩,
  ⟨29595, .cut 0x485, -15⟩,
  ⟨17757, .cut 0x358, -20⟩,
  ⟨600769, .cut 0x1d8, -20⟩,
  ⟨56230, .cut 0x1f, -17⟩
]
theorem checked2 : verifies 85 9 4 12 0x7cec6b085034526000 rows2 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows3 : List (Term 13) := [
  ⟨379147, .cut 0xebf, -13⟩,
  ⟨363349, .cut 0x3df, -19⟩,
  ⟨426540, .cut 0x158, -16⟩,
  ⟨505529, .cut 0xc24, -17⟩,
  ⟨15798, .cut 0xd01, -17⟩,
  ⟨110585, .cut 0xc03, -16⟩,
  ⟨592417, .cut 0x2d8, -20⟩,
  ⟨142180, .cut 0x1f, -17⟩
]
theorem checked3 : verifies 85 9 4 12 0x7d6c5b003a60326000 rows3 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows4 : List (Term 13) := [
  ⟨566038, .cut 0x3ff, -15⟩,
  ⟨566038, .cut 0x3bf, -19⟩,
  ⟨94340, .cut 0x37f, -19⟩,
  ⟨188679, .cut 0x328, -16⟩,
  ⟨94340, .cut 0x319, -19⟩,
  ⟨1132075, .cut 0x3b, -18⟩
]
theorem checked4 : verifies 85 9 4 12 0xec1de32c4c46140004 rows4 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows5 : List (Term 13) := [
  ⟨314961, .edgesLower, -59⟩,
  ⟨787402, .cut 0x37f, -19⟩,
  ⟨393701, .cut 0x3bf, -19⟩,
  ⟨78740, .cut 0x4c4, -16⟩,
  ⟨393701, .cut 0x338, -20⟩,
  ⟨708661, .cut 0x3b, -18⟩
]
theorem checked5 : verifies 85 9 4 12 0xec1de70c4c41380004 rows5 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows6 : List (Term 13) := [
  ⟨232558, .cut 0x3ff, -15⟩,
  ⟨155039, .cut 0x3bf, -19⟩,
  ⟨310078, .cut 0x37f, -19⟩,
  ⟨155039, .cut 0x330, -16⟩,
  ⟨155039, .cut 0x4c2, -16⟩,
  ⟨155039, .cut 0x319, -19⟩,
  ⟨465116, .cut 0x3b, -18⟩,
  ⟨310078, .cut 0x3d, -18⟩
]
theorem checked6 : verifies 85 9 4 12 0xf41de32c4c26140004 rows6 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows7 : List (Term 13) := [
  ⟨229885, .edgesLower, -59⟩,
  ⟨421456, .cut 0x37f, -19⟩,
  ⟨306513, .cut 0x3bf, -19⟩,
  ⟨38314, .cut 0x4c2, -16⟩,
  ⟨306513, .cut 0x338, -20⟩,
  ⟨344828, .cut 0x3b, -18⟩,
  ⟨306513, .cut 0x3d, -18⟩
]
theorem checked7 : verifies 85 9 4 12 0xf41de70c4c21380004 rows7 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows8 : List (Term 13) := [
  ⟨158730, .edgesLower, -59⟩,
  ⟨396825, .cut 0x2ff, -19⟩,
  ⟨396825, .cut 0x1ff, -19⟩,
  ⟨238095, .cut 0x701, -16⟩,
  ⟨396825, .cut 0xf8, -20⟩,
  ⟨555556, .cut 0x3e, -18⟩
]
theorem checked8 : verifies 85 9 4 12 0xf81f1f0d4ca0208400 rows8 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows9 : List (Term 13) := [
  ⟨167598, .cut 0xe3f, -17⟩,
  ⟨307263, .cut 0x67f, -17⟩,
  ⟨43895, .cut 0x9bf, -17⟩,
  ⟨997606, .cut 0x1ff, -17⟩,
  ⟨247406, .cut 0x407, -15⟩,
  ⟨187550, .cut 0xb8, -16⟩,
  ⟨434956, .cut 0x138, -16⟩,
  ⟨91780, .cut 0x74, -16⟩,
  ⟨462889, .cut 0x3e, -20⟩
]
theorem checked9 : verifies 85 9 4 12 0xf83a270b8070e58000 rows9 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows10 : List (Term 13) := [
  ⟨303030, .edgesLower, -59⟩,
  ⟨101010, .cut 0xb3f, -17⟩,
  ⟨101010, .cut 0xcbf, -17⟩,
  ⟨269360, .cut 0x37f, -17⟩,
  ⟨269360, .cut 0x4ff, -17⟩,
  ⟨269360, .cut 0x1ff, -17⟩,
  ⟨168350, .cut 0xb4, -16⟩,
  ⟨168350, .cut 0x12a, -16⟩,
  ⟨437710, .cut 0x3e, -20⟩
]
theorem checked10 : verifies 85 9 4 12 0xf83c254b4151638000 rows10 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows11 : List (Term 13) := [
  ⟨463918, .cut 0xd3f, -17⟩,
  ⟨824742, .cut 0x2ff, -17⟩,
  ⟨721649, .cut 0x1ff, -17⟩,
  ⟨128866, .cut 0x407, -15⟩,
  ⟨128866, .cut 0x219, -15⟩,
  ⟨128866, .cut 0x126, -16⟩,
  ⟨489691, .cut 0x78, -16⟩,
  ⟨360825, .cut 0xb8, -16⟩,
  ⟨103093, .cut 0x3e, -20⟩
]
theorem checked11 : verifies 85 9 4 12 0xf85c0f126190e38000 rows11 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows12 : List (Term 13) := [
  ⟨537229, .cut 0xc7f, -17⟩,
  ⟨122526, .cut 0xa7f, -17⟩,
  ⟨301602, .cut 0x1ff, -18⟩,
  ⟨216777, .cut 0x702, -16⟩,
  ⟨697455, .cut 0x80e, -17⟩,
  ⟨47125, .cut 0x84c, -17⟩,
  ⟨414703, .cut 0x74, -16⟩,
  ⟨254477, .cut 0x3e, -20⟩
]
theorem checked12 : verifies 85 9 4 12 0xf8d88f0744c1c10001 rows12 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows13 : List (Term 13) := [
  ⟨338983, .cut 0xcfe, -16⟩,
  ⟨1864407, .cut 0x37f, -17⟩,
  ⟨338983, .cut 0x78, -16⟩,
  ⟨338983, .cut 0x446, -16⟩,
  ⟨677966, .cut 0x138, -16⟩,
  ⟨338983, .cut 0x238, -16⟩,
  ⟨338983, .cut 0x3e, -20⟩
]
theorem checked13 : verifies 85 9 4 12 0xf91c2704646f008003 rows13 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows14 : List (Term 13) := [
  ⟨241935, .cut 0xcfe, -16⟩,
  ⟨846774, .cut 0x3bf, -17⟩,
  ⟨282258, .cut 0x37f, -17⟩,
  ⟨201613, .cut 0x360, -16⟩,
  ⟨524194, .cut 0x486, -16⟩,
  ⟨806452, .cut 0x138, -16⟩,
  ⟨282258, .cut 0x238, -16⟩
]
theorem checked14 : verifies 85 9 4 12 0xf91c2708686c0c8003 rows14 = true := by rw [← verifiesThirteen_eq]; decide +kernel

def rows15 : List (Term 13) := [
  ⟨476190, .edgesLower, -59⟩,
  ⟨1190476, .cut 0x7cf, -18⟩,
  ⟨476190, .cut 0x18c, -16⟩,
  ⟨952381, .cut 0x1ff, -18⟩,
  ⟨1190476, .cut 0x4f, -18⟩
]
theorem checked15 : verifies 85 9 4 12 0x13c27b85c1306003300 rows15 = true := by rw [← verifiesThirteen_eq]; decide +kernel

end Alpha12ExtraMaskChecks
