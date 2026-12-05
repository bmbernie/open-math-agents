import WeightedSwitchBand92Numeric
import WeightedSwitchBand92Cover57
import WeightedSwitchBand92Cover58
import WeightedSwitchBand92Cover59
import WeightedSwitchBand92Cover60
import WeightedSwitchBand92Cover61
import WeightedSwitchBand92Cover62
import WeightedSwitchBand92Cover63
import WeightedSwitchBand92Cover64
import WeightedSwitchBand92Duals00
import WeightedSwitchBand92Duals01
import WeightedSwitchBand92Duals02
import WeightedSwitchBand92Duals03
import WeightedSwitchBand92Duals04
import WeightedSwitchBand92Duals05
import WeightedSwitchBand92Duals06
import WeightedSwitchBand92Duals07
import WeightedSwitchBand92Duals08
import WeightedSwitchBand92Duals09
import WeightedSwitchBand92Duals10
import WeightedSwitchBandedFinal

namespace Erdos23SwitchSat.Band92
open Finset SimpleGraph N5Reduction
open scoped Classical
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def weightsFor : Nat → List (List Nat)
  | 57 => seeds57
  | 58 => seeds58
  | 59 => seeds59
  | 60 => seeds60
  | 61 => seeds61
  | 62 => seeds62
  | 63 => seeds63
  | 64 => seeds64
  | _ => []

structure SeedInputs where
  seeds : Nat → List GraphSeed
  weights : ∀ h, (seeds h).map GraphSeed.weights = weightsFor h
  enough : ∀ h seed, seed ∈ seeds h → 67-h ≤ seed.target
  positive : ∀ h seed, seed ∈ seeds h → ∀ w ∈ seed.weights, 1 ≤ w

private def checked0 (pool : SeedInputs) : CheckedBandedMode 92 ⟨57,⟨0,9,7⟩⟩ where
  seeds := pool.seeds 57
  enough := pool.enough 57
  positive := pool.positive 57
  boxes := checkedBoxes0
  cover := by rw [pool.weights 57, checkedBoxOrder0]; exact cover57
  checked := checks0

private def checked1 (pool : SeedInputs) : CheckedBandedMode 92 ⟨57,⟨1,7,8⟩⟩ where
  seeds := pool.seeds 57
  enough := pool.enough 57
  positive := pool.positive 57
  boxes := checkedBoxes1
  cover := by rw [pool.weights 57, checkedBoxOrder1]; exact cover57
  checked := checks1

private def checked2 (pool : SeedInputs) : CheckedBandedMode 92 ⟨57,⟨2,5,9⟩⟩ where
  seeds := pool.seeds 57
  enough := pool.enough 57
  positive := pool.positive 57
  boxes := checkedBoxes2
  cover := by rw [pool.weights 57, checkedBoxOrder2]; exact cover57
  checked := checks2

private def checked3 (pool : SeedInputs) : CheckedBandedMode 92 ⟨57,⟨3,3,10⟩⟩ where
  seeds := pool.seeds 57
  enough := pool.enough 57
  positive := pool.positive 57
  boxes := checkedBoxes3
  cover := by rw [pool.weights 57, checkedBoxOrder3]; exact cover57
  checked := checks3

private def checked4 (pool : SeedInputs) : CheckedBandedMode 92 ⟨58,⟨0,10,6⟩⟩ where
  seeds := pool.seeds 58
  enough := pool.enough 58
  positive := pool.positive 58
  boxes := checkedBoxes4
  cover := by rw [pool.weights 58, checkedBoxOrder4]; exact cover58
  checked := checks4

private def checked5 (pool : SeedInputs) : CheckedBandedMode 92 ⟨58,⟨1,8,7⟩⟩ where
  seeds := pool.seeds 58
  enough := pool.enough 58
  positive := pool.positive 58
  boxes := checkedBoxes5
  cover := by rw [pool.weights 58, checkedBoxOrder5]; exact cover58
  checked := checks5

private def checked6 (pool : SeedInputs) : CheckedBandedMode 92 ⟨58,⟨2,6,8⟩⟩ where
  seeds := pool.seeds 58
  enough := pool.enough 58
  positive := pool.positive 58
  boxes := checkedBoxes6
  cover := by rw [pool.weights 58, checkedBoxOrder6]; exact cover58
  checked := checks6

private def checked7 (pool : SeedInputs) : CheckedBandedMode 92 ⟨58,⟨3,4,9⟩⟩ where
  seeds := pool.seeds 58
  enough := pool.enough 58
  positive := pool.positive 58
  boxes := checkedBoxes7
  cover := by rw [pool.weights 58, checkedBoxOrder7]; exact cover58
  checked := checks7

private def checked8 (pool : SeedInputs) : CheckedBandedMode 92 ⟨58,⟨4,2,10⟩⟩ where
  seeds := pool.seeds 58
  enough := pool.enough 58
  positive := pool.positive 58
  boxes := checkedBoxes8
  cover := by rw [pool.weights 58, checkedBoxOrder8]; exact cover58
  checked := checks8

private def checked9 (pool : SeedInputs) : CheckedBandedMode 92 ⟨58,⟨5,0,11⟩⟩ where
  seeds := pool.seeds 58
  enough := pool.enough 58
  positive := pool.positive 58
  boxes := checkedBoxes9
  cover := by rw [pool.weights 58, checkedBoxOrder9]; exact cover58
  checked := checks9

private def checked10 (pool : SeedInputs) : CheckedBandedMode 92 ⟨59,⟨0,11,5⟩⟩ where
  seeds := pool.seeds 59
  enough := pool.enough 59
  positive := pool.positive 59
  boxes := checkedBoxes10
  cover := by rw [pool.weights 59, checkedBoxOrder10]; exact cover59
  checked := checks10

private def checked11 (pool : SeedInputs) : CheckedBandedMode 92 ⟨59,⟨1,9,6⟩⟩ where
  seeds := pool.seeds 59
  enough := pool.enough 59
  positive := pool.positive 59
  boxes := checkedBoxes11
  cover := by rw [pool.weights 59, checkedBoxOrder11]; exact cover59
  checked := checks11

private def checked12 (pool : SeedInputs) : CheckedBandedMode 92 ⟨59,⟨2,7,7⟩⟩ where
  seeds := pool.seeds 59
  enough := pool.enough 59
  positive := pool.positive 59
  boxes := checkedBoxes12
  cover := by rw [pool.weights 59, checkedBoxOrder12]; exact cover59
  checked := checks12

private def checked13 (pool : SeedInputs) : CheckedBandedMode 92 ⟨59,⟨3,5,8⟩⟩ where
  seeds := pool.seeds 59
  enough := pool.enough 59
  positive := pool.positive 59
  boxes := checkedBoxes13
  cover := by rw [pool.weights 59, checkedBoxOrder13]; exact cover59
  checked := checks13

private def checked14 (pool : SeedInputs) : CheckedBandedMode 92 ⟨59,⟨4,3,9⟩⟩ where
  seeds := pool.seeds 59
  enough := pool.enough 59
  positive := pool.positive 59
  boxes := checkedBoxes14
  cover := by rw [pool.weights 59, checkedBoxOrder14]; exact cover59
  checked := checks14

private def checked15 (pool : SeedInputs) : CheckedBandedMode 92 ⟨59,⟨5,1,10⟩⟩ where
  seeds := pool.seeds 59
  enough := pool.enough 59
  positive := pool.positive 59
  boxes := checkedBoxes15
  cover := by rw [pool.weights 59, checkedBoxOrder15]; exact cover59
  checked := checks15

private def checked16 (pool : SeedInputs) : CheckedBandedMode 92 ⟨60,⟨0,12,4⟩⟩ where
  seeds := pool.seeds 60
  enough := pool.enough 60
  positive := pool.positive 60
  boxes := checkedBoxes16
  cover := by rw [pool.weights 60, checkedBoxOrder16]; exact cover60
  checked := checks16

private def checked17 (pool : SeedInputs) : CheckedBandedMode 92 ⟨60,⟨1,10,5⟩⟩ where
  seeds := pool.seeds 60
  enough := pool.enough 60
  positive := pool.positive 60
  boxes := checkedBoxes17
  cover := by rw [pool.weights 60, checkedBoxOrder17]; exact cover60
  checked := checks17

private def checked18 (pool : SeedInputs) : CheckedBandedMode 92 ⟨60,⟨2,8,6⟩⟩ where
  seeds := pool.seeds 60
  enough := pool.enough 60
  positive := pool.positive 60
  boxes := checkedBoxes18
  cover := by rw [pool.weights 60, checkedBoxOrder18]; exact cover60
  checked := checks18

private def checked19 (pool : SeedInputs) : CheckedBandedMode 92 ⟨60,⟨3,6,7⟩⟩ where
  seeds := pool.seeds 60
  enough := pool.enough 60
  positive := pool.positive 60
  boxes := checkedBoxes19
  cover := by rw [pool.weights 60, checkedBoxOrder19]; exact cover60
  checked := checks19

private def checked20 (pool : SeedInputs) : CheckedBandedMode 92 ⟨60,⟨4,4,8⟩⟩ where
  seeds := pool.seeds 60
  enough := pool.enough 60
  positive := pool.positive 60
  boxes := checkedBoxes20
  cover := by rw [pool.weights 60, checkedBoxOrder20]; exact cover60
  checked := checks20

private def checked21 (pool : SeedInputs) : CheckedBandedMode 92 ⟨60,⟨5,2,9⟩⟩ where
  seeds := pool.seeds 60
  enough := pool.enough 60
  positive := pool.positive 60
  boxes := checkedBoxes21
  cover := by rw [pool.weights 60, checkedBoxOrder21]; exact cover60
  checked := checks21

private def checked22 (pool : SeedInputs) : CheckedBandedMode 92 ⟨60,⟨6,0,10⟩⟩ where
  seeds := pool.seeds 60
  enough := pool.enough 60
  positive := pool.positive 60
  boxes := checkedBoxes22
  cover := by rw [pool.weights 60, checkedBoxOrder22]; exact cover60
  checked := checks22

private def checked23 (pool : SeedInputs) : CheckedBandedMode 92 ⟨61,⟨0,13,3⟩⟩ where
  seeds := pool.seeds 61
  enough := pool.enough 61
  positive := pool.positive 61
  boxes := checkedBoxes23
  cover := by rw [pool.weights 61, checkedBoxOrder23]; exact cover61
  checked := checks23

private def checked24 (pool : SeedInputs) : CheckedBandedMode 92 ⟨61,⟨1,11,4⟩⟩ where
  seeds := pool.seeds 61
  enough := pool.enough 61
  positive := pool.positive 61
  boxes := checkedBoxes24
  cover := by rw [pool.weights 61, checkedBoxOrder24]; exact cover61
  checked := checks24

private def checked25 (pool : SeedInputs) : CheckedBandedMode 92 ⟨61,⟨2,9,5⟩⟩ where
  seeds := pool.seeds 61
  enough := pool.enough 61
  positive := pool.positive 61
  boxes := checkedBoxes25
  cover := by rw [pool.weights 61, checkedBoxOrder25]; exact cover61
  checked := checks25

private def checked26 (pool : SeedInputs) : CheckedBandedMode 92 ⟨61,⟨3,7,6⟩⟩ where
  seeds := pool.seeds 61
  enough := pool.enough 61
  positive := pool.positive 61
  boxes := checkedBoxes26
  cover := by rw [pool.weights 61, checkedBoxOrder26]; exact cover61
  checked := checks26

private def checked27 (pool : SeedInputs) : CheckedBandedMode 92 ⟨61,⟨4,5,7⟩⟩ where
  seeds := pool.seeds 61
  enough := pool.enough 61
  positive := pool.positive 61
  boxes := checkedBoxes27
  cover := by rw [pool.weights 61, checkedBoxOrder27]; exact cover61
  checked := checks27

private def checked28 (pool : SeedInputs) : CheckedBandedMode 92 ⟨61,⟨5,3,8⟩⟩ where
  seeds := pool.seeds 61
  enough := pool.enough 61
  positive := pool.positive 61
  boxes := checkedBoxes28
  cover := by rw [pool.weights 61, checkedBoxOrder28]; exact cover61
  checked := checks28

private def checked29 (pool : SeedInputs) : CheckedBandedMode 92 ⟨61,⟨6,1,9⟩⟩ where
  seeds := pool.seeds 61
  enough := pool.enough 61
  positive := pool.positive 61
  boxes := checkedBoxes29
  cover := by rw [pool.weights 61, checkedBoxOrder29]; exact cover61
  checked := checks29

private def checked30 (pool : SeedInputs) : CheckedBandedMode 92 ⟨62,⟨0,14,2⟩⟩ where
  seeds := pool.seeds 62
  enough := pool.enough 62
  positive := pool.positive 62
  boxes := checkedBoxes30
  cover := by rw [pool.weights 62, checkedBoxOrder30]; exact cover62
  checked := checks30

private def checked31 (pool : SeedInputs) : CheckedBandedMode 92 ⟨62,⟨1,12,3⟩⟩ where
  seeds := pool.seeds 62
  enough := pool.enough 62
  positive := pool.positive 62
  boxes := checkedBoxes31
  cover := by rw [pool.weights 62, checkedBoxOrder31]; exact cover62
  checked := checks31

private def checked32 (pool : SeedInputs) : CheckedBandedMode 92 ⟨62,⟨2,10,4⟩⟩ where
  seeds := pool.seeds 62
  enough := pool.enough 62
  positive := pool.positive 62
  boxes := checkedBoxes32
  cover := by rw [pool.weights 62, checkedBoxOrder32]; exact cover62
  checked := checks32

private def checked33 (pool : SeedInputs) : CheckedBandedMode 92 ⟨62,⟨3,8,5⟩⟩ where
  seeds := pool.seeds 62
  enough := pool.enough 62
  positive := pool.positive 62
  boxes := checkedBoxes33
  cover := by rw [pool.weights 62, checkedBoxOrder33]; exact cover62
  checked := checks33

private def checked34 (pool : SeedInputs) : CheckedBandedMode 92 ⟨62,⟨4,6,6⟩⟩ where
  seeds := pool.seeds 62
  enough := pool.enough 62
  positive := pool.positive 62
  boxes := checkedBoxes34
  cover := by rw [pool.weights 62, checkedBoxOrder34]; exact cover62
  checked := checks34

private def checked35 (pool : SeedInputs) : CheckedBandedMode 92 ⟨62,⟨5,4,7⟩⟩ where
  seeds := pool.seeds 62
  enough := pool.enough 62
  positive := pool.positive 62
  boxes := checkedBoxes35
  cover := by rw [pool.weights 62, checkedBoxOrder35]; exact cover62
  checked := checks35

private def checked36 (pool : SeedInputs) : CheckedBandedMode 92 ⟨62,⟨6,2,8⟩⟩ where
  seeds := pool.seeds 62
  enough := pool.enough 62
  positive := pool.positive 62
  boxes := checkedBoxes36
  cover := by rw [pool.weights 62, checkedBoxOrder36]; exact cover62
  checked := checks36

private def checked37 (pool : SeedInputs) : CheckedBandedMode 92 ⟨62,⟨7,0,9⟩⟩ where
  seeds := pool.seeds 62
  enough := pool.enough 62
  positive := pool.positive 62
  boxes := checkedBoxes37
  cover := by rw [pool.weights 62, checkedBoxOrder37]; exact cover62
  checked := checks37

private def checked38 (pool : SeedInputs) : CheckedBandedMode 92 ⟨63,⟨0,15,1⟩⟩ where
  seeds := pool.seeds 63
  enough := pool.enough 63
  positive := pool.positive 63
  boxes := checkedBoxes38
  cover := by rw [pool.weights 63, checkedBoxOrder38]; exact cover63
  checked := checks38

private def checked39 (pool : SeedInputs) : CheckedBandedMode 92 ⟨63,⟨1,13,2⟩⟩ where
  seeds := pool.seeds 63
  enough := pool.enough 63
  positive := pool.positive 63
  boxes := checkedBoxes39
  cover := by rw [pool.weights 63, checkedBoxOrder39]; exact cover63
  checked := checks39

private def checked40 (pool : SeedInputs) : CheckedBandedMode 92 ⟨63,⟨2,11,3⟩⟩ where
  seeds := pool.seeds 63
  enough := pool.enough 63
  positive := pool.positive 63
  boxes := checkedBoxes40
  cover := by rw [pool.weights 63, checkedBoxOrder40]; exact cover63
  checked := checks40

private def checked41 (pool : SeedInputs) : CheckedBandedMode 92 ⟨63,⟨3,9,4⟩⟩ where
  seeds := pool.seeds 63
  enough := pool.enough 63
  positive := pool.positive 63
  boxes := checkedBoxes41
  cover := by rw [pool.weights 63, checkedBoxOrder41]; exact cover63
  checked := checks41

private def checked42 (pool : SeedInputs) : CheckedBandedMode 92 ⟨63,⟨4,7,5⟩⟩ where
  seeds := pool.seeds 63
  enough := pool.enough 63
  positive := pool.positive 63
  boxes := checkedBoxes42
  cover := by rw [pool.weights 63, checkedBoxOrder42]; exact cover63
  checked := checks42

private def checked43 (pool : SeedInputs) : CheckedBandedMode 92 ⟨63,⟨5,5,6⟩⟩ where
  seeds := pool.seeds 63
  enough := pool.enough 63
  positive := pool.positive 63
  boxes := checkedBoxes43
  cover := by rw [pool.weights 63, checkedBoxOrder43]; exact cover63
  checked := checks43

private def checked44 (pool : SeedInputs) : CheckedBandedMode 92 ⟨63,⟨6,3,7⟩⟩ where
  seeds := pool.seeds 63
  enough := pool.enough 63
  positive := pool.positive 63
  boxes := checkedBoxes44
  cover := by rw [pool.weights 63, checkedBoxOrder44]; exact cover63
  checked := checks44

private def checked45 (pool : SeedInputs) : CheckedBandedMode 92 ⟨63,⟨7,1,8⟩⟩ where
  seeds := pool.seeds 63
  enough := pool.enough 63
  positive := pool.positive 63
  boxes := checkedBoxes45
  cover := by rw [pool.weights 63, checkedBoxOrder45]; exact cover63
  checked := checks45

private def checked46 (pool : SeedInputs) : CheckedBandedMode 92 ⟨64,⟨0,16,0⟩⟩ where
  seeds := pool.seeds 64
  enough := pool.enough 64
  positive := pool.positive 64
  boxes := checkedBoxes46
  cover := by rw [pool.weights 64, checkedBoxOrder46]; exact cover64
  checked := checks46

private def checked47 (pool : SeedInputs) : CheckedBandedMode 92 ⟨64,⟨1,14,1⟩⟩ where
  seeds := pool.seeds 64
  enough := pool.enough 64
  positive := pool.positive 64
  boxes := checkedBoxes47
  cover := by rw [pool.weights 64, checkedBoxOrder47]; exact cover64
  checked := checks47

private def checked48 (pool : SeedInputs) : CheckedBandedMode 92 ⟨64,⟨2,12,2⟩⟩ where
  seeds := pool.seeds 64
  enough := pool.enough 64
  positive := pool.positive 64
  boxes := checkedBoxes48
  cover := by rw [pool.weights 64, checkedBoxOrder48]; exact cover64
  checked := checks48

private def checked49 (pool : SeedInputs) : CheckedBandedMode 92 ⟨64,⟨3,10,3⟩⟩ where
  seeds := pool.seeds 64
  enough := pool.enough 64
  positive := pool.positive 64
  boxes := checkedBoxes49
  cover := by rw [pool.weights 64, checkedBoxOrder49]; exact cover64
  checked := checks49

private def checked50 (pool : SeedInputs) : CheckedBandedMode 92 ⟨64,⟨4,8,4⟩⟩ where
  seeds := pool.seeds 64
  enough := pool.enough 64
  positive := pool.positive 64
  boxes := checkedBoxes50
  cover := by rw [pool.weights 64, checkedBoxOrder50]; exact cover64
  checked := checks50

private def checked51 (pool : SeedInputs) : CheckedBandedMode 92 ⟨64,⟨5,6,5⟩⟩ where
  seeds := pool.seeds 64
  enough := pool.enough 64
  positive := pool.positive 64
  boxes := checkedBoxes51
  cover := by rw [pool.weights 64, checkedBoxOrder51]; exact cover64
  checked := checks51

private def checked52 (pool : SeedInputs) : CheckedBandedMode 92 ⟨64,⟨6,4,6⟩⟩ where
  seeds := pool.seeds 64
  enough := pool.enough 64
  positive := pool.positive 64
  boxes := checkedBoxes52
  cover := by rw [pool.weights 64, checkedBoxOrder52]; exact cover64
  checked := checks52

private def checked53 (pool : SeedInputs) : CheckedBandedMode 92 ⟨64,⟨7,2,7⟩⟩ where
  seeds := pool.seeds 64
  enough := pool.enough 64
  positive := pool.positive 64
  boxes := checkedBoxes53
  cover := by rw [pool.weights 64, checkedBoxOrder53]; exact cover64
  checked := checks53

private def checked54 (pool : SeedInputs) : CheckedBandedMode 92 ⟨64,⟨8,0,8⟩⟩ where
  seeds := pool.seeds 64
  enough := pool.enough 64
  positive := pool.positive 64
  boxes := checkedBoxes54
  cover := by rw [pool.weights 64, checkedBoxOrder54]; exact cover64
  checked := checks54

private theorem allCovered (pool : SeedInputs) (mode : SwitchMode)
    (mem : mode ∈ degreeEightModes 92) : Nonempty (CheckedBandedMode 92 mode) := by
  have hm : mode ∈ modes := by
    rw [← List.mem_toFinset, ← exactModes]
    exact List.mem_toFinset.mpr mem
  simp only [modes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨checked0 pool⟩
  · exact ⟨checked1 pool⟩
  · exact ⟨checked2 pool⟩
  · exact ⟨checked3 pool⟩
  · exact ⟨checked4 pool⟩
  · exact ⟨checked5 pool⟩
  · exact ⟨checked6 pool⟩
  · exact ⟨checked7 pool⟩
  · exact ⟨checked8 pool⟩
  · exact ⟨checked9 pool⟩
  · exact ⟨checked10 pool⟩
  · exact ⟨checked11 pool⟩
  · exact ⟨checked12 pool⟩
  · exact ⟨checked13 pool⟩
  · exact ⟨checked14 pool⟩
  · exact ⟨checked15 pool⟩
  · exact ⟨checked16 pool⟩
  · exact ⟨checked17 pool⟩
  · exact ⟨checked18 pool⟩
  · exact ⟨checked19 pool⟩
  · exact ⟨checked20 pool⟩
  · exact ⟨checked21 pool⟩
  · exact ⟨checked22 pool⟩
  · exact ⟨checked23 pool⟩
  · exact ⟨checked24 pool⟩
  · exact ⟨checked25 pool⟩
  · exact ⟨checked26 pool⟩
  · exact ⟨checked27 pool⟩
  · exact ⟨checked28 pool⟩
  · exact ⟨checked29 pool⟩
  · exact ⟨checked30 pool⟩
  · exact ⟨checked31 pool⟩
  · exact ⟨checked32 pool⟩
  · exact ⟨checked33 pool⟩
  · exact ⟨checked34 pool⟩
  · exact ⟨checked35 pool⟩
  · exact ⟨checked36 pool⟩
  · exact ⟨checked37 pool⟩
  · exact ⟨checked38 pool⟩
  · exact ⟨checked39 pool⟩
  · exact ⟨checked40 pool⟩
  · exact ⟨checked41 pool⟩
  · exact ⟨checked42 pool⟩
  · exact ⟨checked43 pool⟩
  · exact ⟨checked44 pool⟩
  · exact ⟨checked45 pool⟩
  · exact ⟨checked46 pool⟩
  · exact ⟨checked47 pool⟩
  · exact ⟨checked48 pool⟩
  · exact ⟨checked49 pool⟩
  · exact ⟨checked50 pool⟩
  · exact ⟨checked51 pool⟩
  · exact ⟨checked52 pool⟩
  · exact ⟨checked53 pool⟩
  · exact ⟨checked54 pool⟩

theorem maximum_eight_impossible_92_of_seeds (pool : SeedInputs)
    (G : SimpleGraph V) (tf : G.CliqueFree 3) (edges : G.edgeFinset.card = 92)
    (bad : ∀ c, 52 ≤ loss G c univ) (minimum : ∀ a, 6 ≤ G.degree a)
    (maximum : ∀ a, G.degree a ≤ 8)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y) : False := by
  exact degree_eight_banded_eliminates 92 (by decide) (allCovered pool) G tf edges bad minimum maximum saturated

#print axioms maximum_eight_impossible_92_of_seeds
end Erdos23SwitchSat.Band92

