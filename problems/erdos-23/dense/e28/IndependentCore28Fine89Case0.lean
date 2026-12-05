import IndependentCore28Fine89Case0Part0
import IndependentCore28Fine89Case0Part1
import IndependentCore28Fine89Case0Part2
import IndependentCore28Fine89Case0Part3
import IndependentCore28Fine89Case0Part4
import IndependentCore28Fine89Case0Part5
import IndependentCore28Fine89Case0Part6
import IndependentCore28Fine89Case0Part7
namespace N5Reduction.Core28Histograms.Fine89Case0
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem pairs : checkEntries (unpack 24 71468258951429) entries cert.rectangles 1 = true := by
  change checkEntryRows (unpack 24 71468258951429) entries entries 0 1 = true
  conv_lhs => arg 2; rw [entries]
  simp only [List.flatten_cons,List.flatten_nil,checkEntryRows_append,checkEntryRows_nil,check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21,Bool.and_true]

def witness : BaseWitness (unpack 24 71468258951429) (unpack 5 83216) :=
  checkedCachedWitness _ _ cert 1 entries (by decide +kernel) (by decide +kernel) pairs (by decide +kernel)

def box : WitnessCase := ⟨unpack 24 71468258951429,unpack 5 83216,witness⟩

end N5Reduction.Core28Histograms.Fine89Case0
