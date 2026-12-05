import WeightedSwitchBoxes
namespace WeightedSwitchHigh
open Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0
def seeds57 : List (List ℕ) := [[5,5,4],[6,5],[4,4,2,2,2,2,2,2,2],[5,4,4],[6,4,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2],[4,4,4,4,2],[4,3,3,3,3,3],[5,2,2,2,2,2,2,2],[5,5,3,3,2],[4,4,4,2,2,2,2],[6,4,4],[3,3,3,3,3,2],[5,3,3,3,2,2,2,2],[5,4,2,2,2,2],[6,2,2,2,2,2,2,2],[6,6],[4,4,4,3,2],[5,4,4,3,3,2,1],[6,3,2,2,2,2],[5,5,2,2,2,2,2],[4,4,3,2,2,2,2],[4,3,3,3,2,2,2,2,2,2]]
def boxes57 : List GainBox := [boxLiteral [16,4,4,2,2,0],boxLiteral [16,4,4,4,0,0],boxLiteral [16,5,3,2,2,0],boxLiteral [16,5,5,2,1,1],boxLiteral [16,6,3,3,0,0],boxLiteral [16,6,4,2,0,0],boxLiteral [16,7,1,1,1,1],boxLiteral [16,7,4,1,1,0],boxLiteral [16,8,2,2,0,0],boxLiteral [16,9,4,1,0,0],boxLiteral [16,10,3,1,0,0],boxLiteral [16,10,4,0,0,0],boxLiteral [16,16,0,0,0,0]]
theorem covers57 : checkBoxCover seeds57 boxes57 = true := by decide +kernel
def seeds58 : List (List ℕ) := [[5,5,4],[6,5],[4,4,2,2,2,2,2,2,2],[5,4,4],[2,2,2,2,2,2,2,2,2],[4,3,3,3,2],[6,4,2,2,2,2],[5,3,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2],[4,4,4,4,2],[4,4,4],[4,3,3,3,3,3],[5,2,2,2,2,2,2,2],[5,5,3,3,2],[4,4,4,2,2,2,2],[4,2,2,2,2,2,2],[6,4,4],[6,3,3],[3,3,3,3,3,2],[5,5],[5,3,3,3,2,2,2,2],[5,4,2,2,2,2],[6,2,2,2,2,2,2,2],[6,6],[4,4,4,3,2],[6,2,2,2,1,1,1,1],[5,4,4,3,3,2,1],[6,3,2,2,2,2],[5,5,2,2,2,2,2],[4,4,3,2,2,2,2],[4,3,3,3,2,2,2,2,2,2]]
def boxes58 : List GainBox := [boxLiteral [7,5,2,2,1,1],boxLiteral [7,6,1,1,1,1],boxLiteral [16,3,2,2,1,1],boxLiteral [16,4,4,2,1,0],boxLiteral [16,5,3,2,1,0],boxLiteral [16,5,5,0,0,0],boxLiteral [16,6,1,1,1,0],boxLiteral [16,6,3,2,0,0],boxLiteral [16,8,4,0,0,0]]
theorem covers58 : checkBoxCover seeds58 boxes58 = true := by decide +kernel
def seeds59 : List (List ℕ) := [[5,5,4],[6,5],[4,4,2,2,2,2,2,2,2],[5,4,4],[2,2,2,2,2,2,2,2,2],[4,3,3,3,2],[6,4,2,2,2,2],[5,4],[5,3,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2],[4,4,4,4,2],[4,4,4],[4,3,3,3,3,3],[5,2,2,2,2,2,2,2],[5,5,3,3,2],[4,4,4,2,2,2,2],[4,2,2,2,2,2,2],[6,4,4],[6,3,3],[3,3,3,3,3,2],[5,5],[5,3,3,3,2,2,2,2],[4,4,3],[2,2,2,2,2,2,2,2,1],[5,4,2,2,2,2],[6,2,2,2,2,2,2,2],[6,6],[4,4,4,3,2],[6,2,2,2,1,1,1,1],[5,4,4,3,3,2,1],[6,3,2,2,2,2],[5,5,2,2,2,2,2],[3,3,2,2,2,2,1],[4,4,3,2,2,2,2],[4,3,3,3,2,2,2,2,2,2]]
def boxes59 : List GainBox := [boxLiteral [6,6,2,2,0,0],boxLiteral [6,6,3,1,0,0],boxLiteral [6,6,4,0,0,0],boxLiteral [7,5,2,1,1,1],boxLiteral [7,6,1,1,1,1],boxLiteral [8,8,1,0,0,0],boxLiteral [16,3,2,1,1,1],boxLiteral [16,4,4,1,1,0],boxLiteral [16,5,2,2,0,0],boxLiteral [16,5,3,1,1,0],boxLiteral [16,5,5,0,0,0],boxLiteral [16,6,1,1,1,0],boxLiteral [16,7,1,0,0,0]]
theorem covers59 : checkBoxCover seeds59 boxes59 = true := by decide +kernel
def modes : List SwitchMode := [⟨57,⟨3,5,8⟩⟩,⟨57,⟨4,3,9⟩⟩,⟨57,⟨5,1,10⟩⟩,⟨58,⟨3,6,7⟩⟩,⟨58,⟨4,4,8⟩⟩,⟨58,⟨5,2,9⟩⟩,⟨58,⟨6,0,10⟩⟩,⟨59,⟨4,5,7⟩⟩,⟨59,⟨5,3,8⟩⟩,⟨59,⟨6,1,9⟩⟩]
theorem exactModes : ((candidateModes.filter fun mode => decide (57 ≤ mode.mass)).toFinset) = modes.toFinset := by decide +kernel
end WeightedSwitchHigh
