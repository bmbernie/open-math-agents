import IndependentCore28BaseCached

namespace N5Reduction.Core28Histograms.Fine89Case1

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def cert : BaseDual where
  sizes := fun h => match h with
    | 5 => 26667
    | _ => 0
  incidences := fun t => match t with
    | (3, 5) => 46667
    | (3, 6) => 46667
    | (4, 2) => -93333
    | (5, 3) => -93333
    | _ => 0
  pairCounts := fun q h => match pack q,h with
    | 1099514773505, 5 => -5000
    | 1099514773760, 5 => -5000
    | 17592189190145, 5 => -6667
    | 17592189190400, 5 => -6667
    | 18691699769345, 5 => 6667
    | 18691699769600, 5 => 6667
    | 35184374185985, 5 => 6667
    | 35184374186240, 5 => 6667
    | 36283884765185, 5 => 6667
    | 36283884765440, 5 => 6667
    | 52776559181825, 5 => 6667
    | 52776559182080, 5 => 6667
    | 53876069761025, 5 => 6667
    | 53876069761280, 5 => 6667
    | 53876070809600, 5 => 6667
    | 70368744177665, 5 => 6667
    | 70368744177920, 5 => 6667
    | 70368745226240, 5 => 3333
    | 71468255805440, 5 => 6667
    | _, _ => 0
  pairMoments := fun q => match pack q with
    | 36283885813760 => 3333
    | 52776560230400 => 3333
    | 70368745226240 => 1667
    | _ => 0
  cutWeights := fun q => match pack q with
    | 1099514773505 => 5000
    | 1099514773760 => 5000
    | 17592189190145 => 6667
    | 17592189190400 => 6667
    | _ => 0
  rectangles := 0
  average := 0

def block0 : List BaseEntry := [
  BaseEntry.literal 71468255805440 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 70368745226240 5 [0, 3333, 0, 0, 0] 1667 0,
  BaseEntry.literal 53876070809600 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 71468256854016 6 [0, 0, 0, 0, 0] 0 0]
def block1 : List BaseEntry := [
  BaseEntry.literal 52776560230400 5 [0, 0, 0, 0, 0] 3333 0,
  BaseEntry.literal 70368746274816 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 36283885813760 5 [0, 0, 0, 0, 0] 3333 0,
  BaseEntry.literal 53876071858176 6 [0, 0, 0, 0, 0] 0 0]
def block2 : List BaseEntry := [
  BaseEntry.literal 35184375234560 5 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776561278976 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 18691700817920 5 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 36283886862336 6 [0, 0, 0, 0, 0] 0 0]
def block3 : List BaseEntry := [
  BaseEntry.literal 70368744177920 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 53876069761280 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 71468255805696 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776559182080 5 [0, 6667, 0, 0, 0] 0 0]
def block4 : List BaseEntry := [
  BaseEntry.literal 70368745226496 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 36283884765440 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 53876070809856 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 35184374186240 5 [0, 6667, 0, 0, 0] 0 0]
def block5 : List BaseEntry := [
  BaseEntry.literal 52776560230656 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 18691699769600 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 36283885814016 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 17592189190400 5 [0, -6667, 0, 0, 0] 0 6667]
def block6 : List BaseEntry := [
  BaseEntry.literal 35184375234816 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 1099514773760 5 [0, -5000, 0, 0, 0] 0 5000,
  BaseEntry.literal 18691700818176 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 70368744177665 5 [0, 6667, 0, 0, 0] 0 0]
def block7 : List BaseEntry := [
  BaseEntry.literal 53876069761025 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 71468255805441 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776559181825 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 70368745226241 6 [0, 0, 0, 0, 0] 0 0]
def block8 : List BaseEntry := [
  BaseEntry.literal 36283884765185 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 53876070809601 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 35184374185985 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 52776560230401 6 [0, 0, 0, 0, 0] 0 0]
def block9 : List BaseEntry := [
  BaseEntry.literal 18691699769345 5 [0, 6667, 0, 0, 0] 0 0,
  BaseEntry.literal 36283885813761 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 17592189190145 5 [0, -6667, 0, 0, 0] 0 6667,
  BaseEntry.literal 35184375234561 6 [0, 0, 0, 0, 0] 0 0]
def block10 : List BaseEntry := [
  BaseEntry.literal 1099514773505 5 [0, -5000, 0, 0, 0] 0 5000,
  BaseEntry.literal 18691700817921 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 70368744177921 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 53876069761281 6 [0, 0, 0, 0, 0] 0 0]
def block11 : List BaseEntry := [
  BaseEntry.literal 70368744177666 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 53876069761026 6 [0, 0, 0, 0, 0] 0 0]

def entries : List BaseEntry := [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11].flatten

theorem check0 : checkEntryRows (unpack 24 71468258951429) block0 entries 0 1 = true := by decide +kernel
theorem check1 : checkEntryRows (unpack 24 71468258951429) block1 entries 0 1 = true := by decide +kernel
theorem check2 : checkEntryRows (unpack 24 71468258951429) block2 entries 0 1 = true := by decide +kernel
theorem check3 : checkEntryRows (unpack 24 71468258951429) block3 entries 0 1 = true := by decide +kernel
theorem check4 : checkEntryRows (unpack 24 71468258951429) block4 entries 0 1 = true := by decide +kernel
theorem check5 : checkEntryRows (unpack 24 71468258951429) block5 entries 0 1 = true := by decide +kernel
theorem check6 : checkEntryRows (unpack 24 71468258951429) block6 entries 0 1 = true := by decide +kernel
theorem check7 : checkEntryRows (unpack 24 71468258951429) block7 entries 0 1 = true := by decide +kernel
theorem check8 : checkEntryRows (unpack 24 71468258951429) block8 entries 0 1 = true := by decide +kernel
theorem check9 : checkEntryRows (unpack 24 71468258951429) block9 entries 0 1 = true := by decide +kernel
theorem check10 : checkEntryRows (unpack 24 71468258951429) block10 entries 0 1 = true := by decide +kernel
theorem check11 : checkEntryRows (unpack 24 71468258951429) block11 entries 0 1 = true := by decide +kernel

theorem pairs : checkEntries (unpack 24 71468258951429) entries cert.rectangles 1 = true := by
  change checkEntryRows (unpack 24 71468258951429) entries entries 0 1 = true
  conv_lhs => arg 2; rw [entries]
  simp only [List.flatten_cons,List.flatten_nil,checkEntryRows_append,checkEntryRows_nil,check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11,Bool.and_true]

def witness : BaseWitness (unpack 24 71468258951429) (unpack 5 22016) :=
  checkedCachedWitness _ _ cert 1 entries (by decide +kernel) (by decide +kernel) pairs (by decide +kernel)

def box : WitnessCase := ⟨unpack 24 71468258951429,unpack 5 22016,witness⟩

end N5Reduction.Core28Histograms.Fine89Case1
