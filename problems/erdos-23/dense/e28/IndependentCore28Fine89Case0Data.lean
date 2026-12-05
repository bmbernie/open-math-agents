import IndependentCore28BaseCached

namespace N5Reduction.Core28Histograms.Fine89Case0

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def cert : BaseDual where
  sizes := fun h => match h with
    | 4 => 62500
    | 5 => 37500
    | _ => 0
  incidences := fun t => match t with
    | (3, 5) => 62500
    | (3, 6) => 62500
    | (4, 2) => -125000
    | (5, 3) => -125000
    | _ => 0
  pairCounts := fun q h => match pack q,h with
    | 1099514773505, 5 => -8333
    | 1099514773760, 5 => -8333
    | 17592189190145, 5 => -12500
    | 17592189190400, 5 => -12500
    | 18691699769345, 5 => 12500
    | 18691699769600, 5 => 12500
    | 35184374185985, 5 => 12500
    | 35184374186240, 5 => 12500
    | 36283884765185, 5 => 12500
    | 36283884765440, 5 => 12500
    | 52776559181825, 5 => 9028
    | 52776559182080, 5 => 12500
    | 53876069761025, 5 => 12500
    | 53876069761280, 5 => 12500
    | 53876070809600, 5 => 12500
    | 70368744177665, 5 => 12500
    | 70368744177920, 5 => 12500
    | 70368745226240, 5 => 4167
    | 71468255805440, 5 => 12500
    | _, _ => 0
  pairMoments := fun q => match pack q with
    | 36283885813760 => 6250
    | 52776559181825 => 3472
    | 52776560230400 => 6250
    | 70368745226240 => 4167
    | _ => 0
  cutWeights := fun q => match pack q with
    | 1099514773505 => 8333
    | 1099514773760 => 8333
    | 17592189190145 => 12500
    | 17592189190400 => 12500
    | _ => 0
  rectangles := 0
  average := 0

def block0 : List BaseEntry := [
  BaseEntry.literal 70368744177664 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 53876069761024 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 71468255805440 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 52776559181824 4 [0, 0, 0, 0, 0] 0 0]
def block1 : List BaseEntry := [
  BaseEntry.literal 70368745226240 5 [0, 4167, 0, 0, 0] 4167 0,
  BaseEntry.literal 36283884765184 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 53876070809600 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 71468256854016 6 [0, 0, 0, 0, 0] 0 0]
def block2 : List BaseEntry := [
  BaseEntry.literal 35184374185984 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776560230400 5 [0, 0, 0, 0, 0] 6250 0,
  BaseEntry.literal 70368746274816 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 18691699769344 4 [0, 0, 0, 0, 0] 0 0]
def block3 : List BaseEntry := [
  BaseEntry.literal 36283885813760 5 [0, 0, 0, 0, 0] 6250 0,
  BaseEntry.literal 53876071858176 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 71468257902592 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 17592189190144 4 [0, 0, 0, 0, 0] 0 0]
def block4 : List BaseEntry := [
  BaseEntry.literal 35184375234560 5 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776561278976 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 70368747323392 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 1099514773504 4 [0, 0, 0, 0, 0] 0 0]
def block5 : List BaseEntry := [
  BaseEntry.literal 18691700817920 5 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 36283886862336 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 53876072906752 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776558133504 4 [0, 0, 0, 0, 0] 0 0]
def block6 : List BaseEntry := [
  BaseEntry.literal 70368744177920 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 36283883716864 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 53876069761280 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 71468255805696 6 [0, 0, 0, 0, 0] 0 0]
def block7 : List BaseEntry := [
  BaseEntry.literal 35184373137664 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776559182080 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 70368745226496 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 18691698721024 4 [0, 0, 0, 0, 0] 0 0]
def block8 : List BaseEntry := [
  BaseEntry.literal 36283884765440 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 53876070809856 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 71468256854272 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 17592188141824 4 [0, 0, 0, 0, 0] 0 0]
def block9 : List BaseEntry := [
  BaseEntry.literal 35184374186240 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 52776560230656 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 70368746275072 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 1099513725184 4 [0, 0, 0, 0, 0] 0 0]
def block10 : List BaseEntry := [
  BaseEntry.literal 18691699769600 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 36283885814016 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 53876071858432 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 17592189190400 5 [0, -12500, 0, 0, 0] 0 12500]
def block11 : List BaseEntry := [
  BaseEntry.literal 35184375234816 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776561279232 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 1099514773760 5 [0, -8333, 0, 0, 0] 0 8333,
  BaseEntry.literal 18691700818176 6 [0, 0, 0, 0, 0] 0 0]
def block12 : List BaseEntry := [
  BaseEntry.literal 36283886862592 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776558133249 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 70368744177665 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 36283883716609 4 [0, 0, 0, 0, 0] 0 0]
def block13 : List BaseEntry := [
  BaseEntry.literal 53876069761025 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 71468255805441 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 35184373137409 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776559181825 5 [0, 9028, 0, 0, 0] 3472 0]
def block14 : List BaseEntry := [
  BaseEntry.literal 70368745226241 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 18691698720769 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 36283884765185 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 53876070809601 6 [0, 0, 0, 0, 0] 0 0]
def block15 : List BaseEntry := [
  BaseEntry.literal 71468256854017 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 17592188141569 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 35184374185985 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 52776560230401 6 [0, 0, 0, 0, 0] 0 0]
def block16 : List BaseEntry := [
  BaseEntry.literal 70368746274817 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 1099513724929 4 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 18691699769345 5 [0, 12500, 0, 0, 0] 0 0,
  BaseEntry.literal 36283885813761 6 [0, 0, 0, 0, 0] 0 0]
def block17 : List BaseEntry := [
  BaseEntry.literal 53876071858177 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 17592189190145 5 [0, -12500, 0, 0, 0] 0 12500,
  BaseEntry.literal 35184375234561 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 52776561278977 7 [0, 0, 0, 0, 0] 0 0]
def block18 : List BaseEntry := [
  BaseEntry.literal 1099514773505 5 [0, -8333, 0, 0, 0] 0 8333,
  BaseEntry.literal 18691700817921 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 36283886862337 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 70368744177921 6 [0, 0, 0, 0, 0] 0 0]
def block19 : List BaseEntry := [
  BaseEntry.literal 53876069761281 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 71468255805697 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 70368745226497 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 53876070809857 7 [0, 0, 0, 0, 0] 0 0]
def block20 : List BaseEntry := [
  BaseEntry.literal 70368744177666 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 53876069761026 6 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 71468255805442 7 [0, 0, 0, 0, 0] 0 0,
  BaseEntry.literal 70368745226242 7 [0, 0, 0, 0, 0] 0 0]
def block21 : List BaseEntry := [
  BaseEntry.literal 53876070809602 7 [0, 0, 0, 0, 0] 0 0]

def entries : List BaseEntry := [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21].flatten

end N5Reduction.Core28Histograms.Fine89Case0
