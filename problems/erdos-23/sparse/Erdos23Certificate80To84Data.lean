import GramBlockReplay
import FlagHosts6

/-! Exact order-six flag coefficients for 80–84 edges. -/

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def roots0_0 (B : AdjMatrix 6) : RootSource B 0 0 := RootSource.empty B 0

def roots1_0 (B : AdjMatrix 6) : RootSource B 1 0 :=
  RootSource.extend (roots0_0 B) (by decide +kernel)

def roots2_0 (B : AdjMatrix 6) : RootSource B 2 0 :=
  RootSource.extend (roots1_0 B) (by decide +kernel)

def roots2_1 (B : AdjMatrix 6) : RootSource B 2 1 :=
  RootSource.extend (roots1_0 B) (by decide +kernel)

def roots3_0 (B : AdjMatrix 6) : RootSource B 3 0 :=
  RootSource.extend (roots2_0 B) (by decide +kernel)

def roots3_1 (B : AdjMatrix 6) : RootSource B 3 1 :=
  RootSource.extend (roots2_0 B) (by decide +kernel)

def roots3_3 (B : AdjMatrix 6) : RootSource B 3 3 :=
  RootSource.extend (roots2_0 B) (by decide +kernel)

def roots4_0 (B : AdjMatrix 6) : RootSource B 4 0 :=
  RootSource.extend (roots3_0 B) (by decide +kernel)

def roots4_1 (B : AdjMatrix 6) : RootSource B 4 1 :=
  RootSource.extend (roots3_0 B) (by decide +kernel)

def roots4_3 (B : AdjMatrix 6) : RootSource B 4 3 :=
  RootSource.extend (roots3_0 B) (by decide +kernel)

def roots4_11 (B : AdjMatrix 6) : RootSource B 4 11 :=
  RootSource.extend (roots3_0 B) (by decide +kernel)

def roots4_12 (B : AdjMatrix 6) : RootSource B 4 12 :=
  RootSource.extend (roots3_1 B) (by decide +kernel)

def roots4_13 (B : AdjMatrix 6) : RootSource B 4 13 :=
  RootSource.extend (roots3_1 B) (by decide +kernel)

def roots4_30 (B : AdjMatrix 6) : RootSource B 4 30 :=
  RootSource.extend (roots3_3 B) (by decide +kernel)

def g0 : RootedRowGroup 25 6 80 84 := ⟨4, 1, [
  (70265060434800000000000, ⟨RootedGraphRow.ofUpper (k := 4) (by decide) 0x1, by decide⟩),
  (183320334517320000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x1 0xd 0x445 0x0, by decide⟩),
  (47552272018020000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x1 0xf 0x111 0x0, by decide⟩),
  (2086619149560, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x1 [(0x0, 38805), (0x1, 17633), (0x2, 17633), (0x4, -51180), (0x5, -11862), (0x6, -11862), (0x8, -51180), (0x9, -11862), (0xa, -11862), (0xc, -4106), (0xd, -32045), (0xe, -32045)], by decide⟩)
 ]⟩

def score0 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g0, roots4_1 _⟩]

def g1 : RootedRowGroup 25 6 80 84 := ⟨4, 12, [
  (177845237650080000000000, ⟨RootedGraphRow.ofUpper (k := 4) (by decide) 0xc, by decide⟩),
  (26123009351670000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0xc 0xf 0x103 0x0, by decide⟩),
  (28152600322770000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0xc 0xf 0x3 0x0, by decide⟩),
  (2836673283092, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0xc [(0x0, -56941), (0x1, 3544), (0x2, 3544), (0x3, 40950), (0x4, 3544), (0x5, 40950), (0x8, 3544), (0xa, 40950), (0xc, 40950)], by decide⟩),
  (69233045888160000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0xc 0xc 0xf 0x0, by decide⟩)
 ]⟩

def score1 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g1, roots4_12 _⟩]

def g2 : RootedRowGroup 25 6 80 84 := ⟨4, 11, [
  (256921188142080000000000, ⟨RootedGraphRow.ofUpper (k := 4) (by decide) 0xb, by decide⟩),
  (132605965411920000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0xb 0xe 0x3 0x0, by decide⟩),
  (48699644864640000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0xb 0xb 0x1051 0x0, by decide⟩)
 ]⟩

def score2 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g2, roots4_11 _⟩]

def g3 : RootedRowGroup 25 6 80 84 := ⟨4, 30, [
  (109079646928560000000000, ⟨RootedGraphRow.ofUpper (k := 4) (by decide) 0x1e, by decide⟩),
  (10661421611610000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x1e 0xa 0x13 0x0, by decide⟩),
  (15958682274150000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x1e 0xa 0x1a 0x1, by decide⟩),
  (20638375527484, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x1e [(0x1, -41577), (0x2, -41577), (0x3, -39278), (0x4, 41577), (0x8, 41577), (0xc, 39278)], by decide⟩),
  (14407691844788, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x1e [(0x0, -72876), (0x1, 12204), (0x2, 12204), (0x3, 45240), (0x4, 12204), (0x8, 12204), (0xc, 45240)], by decide⟩)
 ]⟩

def score3 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g3, roots4_30 _⟩]

def terms4 : GramRows := [
  (3749564721, [(0x2, 15458), (0x3, -25343), (0x4, -15458), (0x5, 25343), (0xa, 57244), (0xe, -29015), (0x14, -57244), (0x16, 29015)]),
  (9437077776, [(0x2, 27319), (0x3, 1265), (0x4, -27319), (0x5, -1265), (0xa, -42208), (0xe, 49704), (0x14, 42208), (0x16, -49704)]),
  (4962329568, [(0x0, -3079), (0x1, -21743), (0x2, 6623), (0x3, 2028), (0x4, 6623), (0x5, 2028), (0x6, -15147), (0x7, 27630), (0xa, -39789), (0xc, 64296), (0xd, -30754), (0xe, 8177), (0x14, -39789), (0x16, 8177), (0x1e, 7002)]),
  (9466873794, [(0x0, -32389), (0x1, 39317), (0x2, -17903), (0x3, 13657), (0x4, -17903), (0x5, 13657), (0x6, 42870), (0x7, 10645), (0xa, 40005), (0xc, 18974), (0xd, 21716), (0xe, -13231), (0x14, 40005), (0x16, -13231), (0x1e, 7579)]),
  (8297654316, [(0x0, 29430), (0x1, 30650), (0x2, -36148), (0x3, -4212), (0x4, -36148), (0x5, -4212), (0x6, 14044), (0x7, -24654), (0xa, 31309), (0xc, 25596), (0xd, 37172), (0xe, -17473), (0x14, 31309), (0x16, -17473), (0x1e, -11510)]),
  (9063226788, [(0x2, 68802), (0x3, -13446), (0x4, -68802), (0x5, 13446), (0xa, -7867), (0xe, -4859), (0x14, 7867), (0x16, 4859)]),
  (12970856934, [(0x0, -690), (0x1, -29500), (0x2, 14822), (0x3, -18084), (0x4, 14822), (0x5, -18084), (0x6, 35588), (0x7, -6776), (0xa, 32054), (0xc, -22775), (0xd, -35573), (0xe, -14390), (0x14, 32054), (0x16, -14390), (0x1e, -49701)])
]

def g4 : RootedRowGroup 25 6 80 84 := ⟨2, 0, gramRows 0 terms4⟩

private def values4 : Array (Array ℤ) := #[
  #[17171223111733217562, -3974517452886340626, -3571724613910917618, -5085250773891488298, -3571724613910917618, -5085250773891488298, -9802442998960761996, -9646017947456387490, 0, 0, -4299722550985600242, 0, -345860030081678616, 3207050550425184372, -206130272614656138, 0, 0, 0, 0, 0, -4299722550985600242, 0, -206130272614656138, 0, 0, 0, 0, 0, 0, 0, -4796799213423246498, 0],
  #[-3974517452886340626, 36063016932333832098, -22243019676400465446, 10712904312420921114, -22243019676400465446, 10712904312420921114, 7545214223022899388, -2696310262454556510, 0, 0, 14880745920938728026, 0, 15349304752299554148, 34466484917342519664, -4744557318692422686, 0, 0, 0, 0, 0, 14880745920938728026, 0, -4744557318692422686, 0, 0, 0, 0, 0, 0, 0, 18155830877810909094, 0],
  #[-3571724613910917618, -22243019676400465446, 67785762252381416670, -13988636348821342908, -33897928099191183594, 5065894285672782912, -5134125945007193316, 5195997812936495754, 0, 0, -23785787236541301678, 0, -13158638408910097152, -22679848525775576268, 13088197002306075636, 0, 0, 0, 0, 0, 1153038837516772626, 0, -3117032699680747008, 0, 0, 0, 0, 0, 0, 0, -7157273054100715518, 0],
  #[-5085250773891488298, 10712904312420921114, -13988636348821342908, 10237102318233388563, 5065894285672782912, 2113280534754347889, -3448342156848429204, 4105402488278554554, 0, 0, -8825990440632566754, 0, 7547825116301008644, 9543174835650142176, 6300388708240014003, 0, 0, 0, 0, 0, 1143596357904994518, 0, -1584923618540489871, 0, 0, 0, 0, 0, 0, 0, 13110732600447414366, 0],
  #[-3571724613910917618, -22243019676400465446, -33897928099191183594, 5065894285672782912, 67785762252381416670, -13988636348821342908, -5134125945007193316, 5195997812936495754, 0, 0, 1153038837516772626, 0, -13158638408910097152, -22679848525775576268, -3117032699680747008, 0, 0, 0, 0, 0, -23785787236541301678, 0, 13088197002306075636, 0, 0, 0, 0, 0, 0, 0, -7157273054100715518, 0],
  #[-5085250773891488298, 10712904312420921114, 5065894285672782912, 2113280534754347889, -13988636348821342908, 10237102318233388563, -3448342156848429204, 4105402488278554554, 0, 0, 1143596357904994518, 0, 7547825116301008644, 9543174835650142176, -1584923618540489871, 0, 0, 0, 0, 0, -8825990440632566754, 0, 6300388708240014003, 0, 0, 0, 0, 0, 0, 0, 13110732600447414366, 0],
  #[-9802442998960761996, 7545214223022899388, -5134125945007193316, -3448342156848429204, -5134125945007193316, -3448342156848429204, 36601329075256010184, -3757408123508403588, 0, 0, 37671395576864745948, 0, -4662606404133986112, -964070098134557064, -14663043745198383444, 0, 0, 0, 0, 0, 37671395576864745948, 0, -14663043745198383444, 0, 0, 0, 0, 0, 0, 0, -21734011487255246004, 0],
  #[-9646017947456387490, -2696310262454556510, 5195997812936495754, 4105402488278554554, 5195997812936495754, 4105402488278554554, -3757408123508403588, 10500098861049438690, 0, 0, -10646074506725153622, 0, 7493196912432445116, -6505988252852813256, 4626992068723534482, 0, 0, 0, 0, 0, -10646074506725153622, 0, 4626992068723534482, 0, 0, 0, 0, 0, 0, 0, 8446663146270768174, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-4299722550985600242, 14880745920938728026, -23785787236541301678, -8825990440632566754, 1153038837516772626, 1143596357904994518, 37671395576864745948, -10646074506725153622, 0, 0, 74127871600187226570, 0, -8328615470468784288, 9163442500030852068, -42827063087645169354, 0, 0, 0, 0, 0, 14807721004910172066, 0, 8531815916346258102, 0, 0, 0, 0, 0, 0, 0, -22166456816335896750, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-345860030081678616, 15349304752299554148, -13158638408910097152, 7547825116301008644, -13158638408910097152, 7547825116301008644, -4662606404133986112, 7493196912432445116, 0, 0, -8328615470468784288, 0, 36086587104743722638, 12491922528458144226, 772259788295161992, 0, 0, 0, 0, 0, -8328615470468784288, 0, 772259788295161992, 0, 0, 0, 0, 0, 0, 0, 15833081275800924870, 0],
  #[3207050550425184372, 34466484917342519664, -22679848525775576268, 9543174835650142176, -22679848525775576268, 9543174835650142176, -964070098134557064, -6505988252852813256, 0, 0, 9163442500030852068, 0, 12491922528458144226, 37037012290954261782, -2717624207329164084, 0, 0, 0, 0, 0, 9163442500030852068, 0, -2717624207329164084, 0, 0, 0, 0, 0, 0, 0, 19872028489076804334, 0],
  #[-206130272614656138, -4744557318692422686, 13088197002306075636, 6300388708240014003, -3117032699680747008, -1584923618540489871, -14663043745198383444, 4626992068723534482, 0, 0, -42827063087645169354, 0, 772259788295161992, -2717624207329164084, 33893099113714061739, 0, 0, 0, 0, 0, 8531815916346258102, 0, -19476525642481631199, 0, 0, 0, 0, 0, 0, 0, 10280302525779816306, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-4299722550985600242, 14880745920938728026, 1153038837516772626, 1143596357904994518, -23785787236541301678, -8825990440632566754, 37671395576864745948, -10646074506725153622, 0, 0, 14807721004910172066, 0, -8328615470468784288, 9163442500030852068, 8531815916346258102, 0, 0, 0, 0, 0, 74127871600187226570, 0, -42827063087645169354, 0, 0, 0, 0, 0, 0, 0, -22166456816335896750, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-206130272614656138, -4744557318692422686, -3117032699680747008, -1584923618540489871, 13088197002306075636, 6300388708240014003, -14663043745198383444, 4626992068723534482, 0, 0, 8531815916346258102, 0, 772259788295161992, -2717624207329164084, -19476525642481631199, 0, 0, 0, 0, 0, -42827063087645169354, 0, 33893099113714061739, 0, 0, 0, 0, 0, 0, 0, 10280302525779816306, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-4796799213423246498, 18155830877810909094, -7157273054100715518, 13110732600447414366, -7157273054100715518, 13110732600447414366, -21734011487255246004, 8446663146270768174, 0, 0, -22166456816335896750, 0, 15833081275800924870, 19872028489076804334, 10280302525779816306, 0, 0, 0, 0, 0, -22166456816335896750, 0, 10280302525779816306, 0, 0, 0, 0, 0, 0, 0, 33926829486830228760, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def coeff4 (a b : Fin 32) : ℤ := (values4[a.val]?.getD #[])[b.val]?.getD 0

private theorem coeff4Row0 : ∀ b : Fin 32, coeff4 0 b = gramCoefficient terms4 0 b := by
  decide +kernel

private theorem coeff4Row1 : ∀ b : Fin 32, coeff4 1 b = gramCoefficient terms4 1 b := by
  decide +kernel

private theorem coeff4Row2 : ∀ b : Fin 32, coeff4 2 b = gramCoefficient terms4 2 b := by
  decide +kernel

private theorem coeff4Row3 : ∀ b : Fin 32, coeff4 3 b = gramCoefficient terms4 3 b := by
  decide +kernel

private theorem coeff4Row4 : ∀ b : Fin 32, coeff4 4 b = gramCoefficient terms4 4 b := by
  decide +kernel

private theorem coeff4Row5 : ∀ b : Fin 32, coeff4 5 b = gramCoefficient terms4 5 b := by
  decide +kernel

private theorem coeff4Row6 : ∀ b : Fin 32, coeff4 6 b = gramCoefficient terms4 6 b := by
  decide +kernel

private theorem coeff4Row7 : ∀ b : Fin 32, coeff4 7 b = gramCoefficient terms4 7 b := by
  decide +kernel

private theorem coeff4Row8 : ∀ b : Fin 32, coeff4 8 b = gramCoefficient terms4 8 b := by
  decide +kernel

private theorem coeff4Row9 : ∀ b : Fin 32, coeff4 9 b = gramCoefficient terms4 9 b := by
  decide +kernel

private theorem coeff4Row10 : ∀ b : Fin 32, coeff4 10 b = gramCoefficient terms4 10 b := by
  decide +kernel

private theorem coeff4Row11 : ∀ b : Fin 32, coeff4 11 b = gramCoefficient terms4 11 b := by
  decide +kernel

private theorem coeff4Row12 : ∀ b : Fin 32, coeff4 12 b = gramCoefficient terms4 12 b := by
  decide +kernel

private theorem coeff4Row13 : ∀ b : Fin 32, coeff4 13 b = gramCoefficient terms4 13 b := by
  decide +kernel

private theorem coeff4Row14 : ∀ b : Fin 32, coeff4 14 b = gramCoefficient terms4 14 b := by
  decide +kernel

private theorem coeff4Row15 : ∀ b : Fin 32, coeff4 15 b = gramCoefficient terms4 15 b := by
  decide +kernel

private theorem coeff4Row16 : ∀ b : Fin 32, coeff4 16 b = gramCoefficient terms4 16 b := by
  decide +kernel

private theorem coeff4Row17 : ∀ b : Fin 32, coeff4 17 b = gramCoefficient terms4 17 b := by
  decide +kernel

private theorem coeff4Row18 : ∀ b : Fin 32, coeff4 18 b = gramCoefficient terms4 18 b := by
  decide +kernel

private theorem coeff4Row19 : ∀ b : Fin 32, coeff4 19 b = gramCoefficient terms4 19 b := by
  decide +kernel

private theorem coeff4Row20 : ∀ b : Fin 32, coeff4 20 b = gramCoefficient terms4 20 b := by
  decide +kernel

private theorem coeff4Row21 : ∀ b : Fin 32, coeff4 21 b = gramCoefficient terms4 21 b := by
  decide +kernel

private theorem coeff4Row22 : ∀ b : Fin 32, coeff4 22 b = gramCoefficient terms4 22 b := by
  decide +kernel

private theorem coeff4Row23 : ∀ b : Fin 32, coeff4 23 b = gramCoefficient terms4 23 b := by
  decide +kernel

private theorem coeff4Row24 : ∀ b : Fin 32, coeff4 24 b = gramCoefficient terms4 24 b := by
  decide +kernel

private theorem coeff4Row25 : ∀ b : Fin 32, coeff4 25 b = gramCoefficient terms4 25 b := by
  decide +kernel

private theorem coeff4Row26 : ∀ b : Fin 32, coeff4 26 b = gramCoefficient terms4 26 b := by
  decide +kernel

private theorem coeff4Row27 : ∀ b : Fin 32, coeff4 27 b = gramCoefficient terms4 27 b := by
  decide +kernel

private theorem coeff4Row28 : ∀ b : Fin 32, coeff4 28 b = gramCoefficient terms4 28 b := by
  decide +kernel

private theorem coeff4Row29 : ∀ b : Fin 32, coeff4 29 b = gramCoefficient terms4 29 b := by
  decide +kernel

private theorem coeff4Row30 : ∀ b : Fin 32, coeff4 30 b = gramCoefficient terms4 30 b := by
  decide +kernel

private theorem coeff4Row31 : ∀ b : Fin 32, coeff4 31 b = gramCoefficient terms4 31 b := by
  decide +kernel

private theorem coeff4_eq : coeff4 = gramCoefficient terms4 := by
  funext a b
  fin_cases a <;> first | exact coeff4Row0 b | exact coeff4Row1 b | exact coeff4Row2 b | exact coeff4Row3 b | exact coeff4Row4 b | exact coeff4Row5 b | exact coeff4Row6 b | exact coeff4Row7 b | exact coeff4Row8 b | exact coeff4Row9 b | exact coeff4Row10 b | exact coeff4Row11 b | exact coeff4Row12 b | exact coeff4Row13 b | exact coeff4Row14 b | exact coeff4Row15 b | exact coeff4Row16 b | exact coeff4Row17 b | exact coeff4Row18 b | exact coeff4Row19 b | exact coeff4Row20 b | exact coeff4Row21 b | exact coeff4Row22 b | exact coeff4Row23 b | exact coeff4Row24 b | exact coeff4Row25 b | exact coeff4Row26 b | exact coeff4Row27 b | exact coeff4Row28 b | exact coeff4Row29 b | exact coeff4Row30 b | exact coeff4Row31 b

def score4 (word : ℕ) : ℤ := gramBlockExec 25 0 (matrix 6 word) (roots2_0 _) coeff4

private theorem score4_eq (word : ℕ) : score4 word =
    cachedGroupedScoreExec (matrix 6 word) [⟨g4, roots2_0 _⟩] := by
  unfold score4 g4
  rw [coeff4_eq, gramBlockExec_eq (lo := 80) (hi := 84)]

def g5 : RootedRowGroup 25 6 80 84 := ⟨2, 1, [
  (342420382920, ⟨RootedGraphRow.ofMomentCodes (k := 2) (r := 1) (by decide) 0x1 [(0x1, -70711), (0x2, 70711)], by decide⟩)
 ]⟩

def score5 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g5, roots2_1 _⟩]

def g6 : RootedRowGroup 25 6 80 84 := ⟨3, 3, [
  (28693165929120000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x3 0x5 0x5 0x0, by decide⟩)
 ]⟩

def score6 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g6, roots3_3 _⟩]

def g7 : RootedRowGroup 25 6 80 84 := ⟨3, 1, [
  (18485650059030000000000, ⟨RootedGraphRow.ofCutCodes (k := 3) (by decide) 0x1 0x7 0x11 0x0, by decide⟩)
 ]⟩

def score7 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g7, roots3_1 _⟩]

def g8 : RootedRowGroup 25 6 80 84 := ⟨4, 3, [
  (134177698725840000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x3 0xb 0x1051 0x0, by decide⟩),
  (65786208348784, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x3 [(0x2, 54243), (0x4, -54243), (0xa, 45362), (0xc, -45362)], by decide⟩),
  (110670575261400000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x3 0x1 0x5554 0x0, by decide⟩),
  (1061564173472, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x3 [(0x0, 4727), (0x1, 12143), (0x2, 13564), (0x4, 13564), (0x6, -54357), (0x8, -117), (0x9, -17214), (0xa, -41055), (0xc, -41055), (0xe, 53294)], by decide⟩),
  (8428462397872, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0x3 [(0x0, -13297), (0x1, 81199), (0x2, -33184), (0x4, -33184), (0x6, -16368), (0x8, -4723), (0x9, 25250), (0xa, -628), (0xc, -628), (0xe, -9946)], by decide⟩)
 ]⟩

def score8 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g8, roots4_3 _⟩]

def g9 : RootedRowGroup 25 6 80 84 := ⟨4, 0, [
  (42309773615340000000000, ⟨RootedGraphRow.ofCutCodes (k := 4) (by decide) 0x0 0x4 0xef8e 0x0, by decide⟩)
 ]⟩

def score9 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g9, roots4_0 _⟩]

def g10 : RootedRowGroup 25 6 80 84 := ⟨4, 13, [
  (11394868866128, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0xd [(0x1, -38721), (0x2, 38721), (0x4, -20558), (0x5, -55480), (0x8, 20558), (0xa, 55480)], by decide⟩),
  (6561548251984, ⟨RootedGraphRow.ofMomentCodes (k := 4) (r := 1) (by decide) 0xd [(0x0, 33617), (0x1, 24858), (0x2, 24858), (0x4, -31490), (0x5, -51588), (0x8, -31490), (0xa, -51588), (0xc, -18118)], by decide⟩)
 ]⟩

def score10 (word : ℕ) : ℤ :=
  cachedGroupedScoreExec (matrix 6 word) [⟨g10, roots4_13 _⟩]

def terms11 : GramRows := [
  (788337921, [(0x2, 65529), (0x3, -11748), (0x4, -65529), (0x5, 11748), (0xa, 23831), (0x14, -23831)]),
  (6716535105, [(0x0, 8563), (0x1, 26285), (0x2, 24484), (0x3, -57107), (0x4, 24484), (0x5, -57107), (0xa, -20715), (0xc, 5206), (0xd, 25082), (0x14, -20715)])
]

def g11 : RootedRowGroup 25 6 80 84 := ⟨2, 1, gramRows 1 terms11⟩

private def values11 : Array (Array ℤ) := #[
  #[492489728361536745, 1511747344386662775, 1408165188509151660, -3284434300775695305, 1408165188509151660, -3284434300775695305, 0, 0, 0, 0, -1191396090506742225, 0, 299416270682022690, 1442558375191412430, 0, 0, 0, 0, 0, 0, -1191396090506742225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1511747344386662775, 4640462331800003625, 4322506362251903700, -10081905359790861975, 4322506362251903700, -10081905359790861975, 0, 0, 0, 0, -3657111554241471375, 0, 919088715973019550, 4428079749142388850, 0, 0, 0, 0, 0, 0, -3657111554241471375, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1408165188509151660, 4322506362251903700, 7411498477011237441, -9998001572791353072, 641173828362596319, -8784221811581442408, 0, 0, 0, 0, -2175447452012280621, 0, 856114442529328920, 4124675844702387240, 0, 0, 0, 0, 0, 0, -4637618501500991979, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-3284434300775695305, -10081905359790861975, -9998001572791353072, 22012830604455334329, -8784221811581442408, 21795224893477079961, 0, 0, 0, 0, 7724761363613799477, 0, -1996819452275869410, -9620481271990656270, 0, 0, 0, 0, 0, 0, 8166177919480566573, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1408165188509151660, 4322506362251903700, 641173828362596319, -8784221811581442408, 7411498477011237441, -9998001572791353072, 0, 0, 0, 0, -4637618501500991979, 0, 856114442529328920, 4124675844702387240, 0, 0, 0, 0, 0, 0, -2175447452012280621, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-3284434300775695305, -10081905359790861975, -8784221811581442408, 21795224893477079961, -9998001572791353072, 22012830604455334329, 0, 0, 0, 0, 8166177919480566573, 0, -1996819452275869410, -9620481271990656270, 0, 0, 0, 0, 0, 0, 7724761363613799477, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1191396090506742225, -3657111554241471375, -2175447452012280621, 7724761363613799477, -4637618501500991979, 8166177919480566573, 0, 0, 0, 0, 3329850767662263306, 0, -724326526588590450, -3489734525527281150, 0, 0, 0, 0, 0, 0, 2434430445661843944, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[299416270682022690, 919088715973019550, 856114442529328920, -1996819452275869410, 856114442529328920, -1996819452275869410, 0, 0, 0, 0, -724326526588590450, 0, 182034462825015780, 877024279019793660, 0, 0, 0, 0, 0, 0, -724326526588590450, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1442558375191412430, 4428079749142388850, 4124675844702387240, -9620481271990656270, 4124675844702387240, -9620481271990656270, 0, 0, 0, 0, -3489734525527281150, 0, 877024279019793660, 4225417396537546020, 0, 0, 0, 0, 0, 0, -3489734525527281150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[-1191396090506742225, -3657111554241471375, -4637618501500991979, 8166177919480566573, -2175447452012280621, 7724761363613799477, 0, 0, 0, 0, 2434430445661843944, 0, -724326526588590450, -3489734525527281150, 0, 0, 0, 0, 0, 0, 3329850767662263306, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def coeff11 (a b : Fin 32) : ℤ := (values11[a.val]?.getD #[])[b.val]?.getD 0

private theorem coeff11Row0 : ∀ b : Fin 32, coeff11 0 b = gramCoefficient terms11 0 b := by
  decide +kernel

private theorem coeff11Row1 : ∀ b : Fin 32, coeff11 1 b = gramCoefficient terms11 1 b := by
  decide +kernel

private theorem coeff11Row2 : ∀ b : Fin 32, coeff11 2 b = gramCoefficient terms11 2 b := by
  decide +kernel

private theorem coeff11Row3 : ∀ b : Fin 32, coeff11 3 b = gramCoefficient terms11 3 b := by
  decide +kernel

private theorem coeff11Row4 : ∀ b : Fin 32, coeff11 4 b = gramCoefficient terms11 4 b := by
  decide +kernel

private theorem coeff11Row5 : ∀ b : Fin 32, coeff11 5 b = gramCoefficient terms11 5 b := by
  decide +kernel

private theorem coeff11Row6 : ∀ b : Fin 32, coeff11 6 b = gramCoefficient terms11 6 b := by
  decide +kernel

private theorem coeff11Row7 : ∀ b : Fin 32, coeff11 7 b = gramCoefficient terms11 7 b := by
  decide +kernel

private theorem coeff11Row8 : ∀ b : Fin 32, coeff11 8 b = gramCoefficient terms11 8 b := by
  decide +kernel

private theorem coeff11Row9 : ∀ b : Fin 32, coeff11 9 b = gramCoefficient terms11 9 b := by
  decide +kernel

private theorem coeff11Row10 : ∀ b : Fin 32, coeff11 10 b = gramCoefficient terms11 10 b := by
  decide +kernel

private theorem coeff11Row11 : ∀ b : Fin 32, coeff11 11 b = gramCoefficient terms11 11 b := by
  decide +kernel

private theorem coeff11Row12 : ∀ b : Fin 32, coeff11 12 b = gramCoefficient terms11 12 b := by
  decide +kernel

private theorem coeff11Row13 : ∀ b : Fin 32, coeff11 13 b = gramCoefficient terms11 13 b := by
  decide +kernel

private theorem coeff11Row14 : ∀ b : Fin 32, coeff11 14 b = gramCoefficient terms11 14 b := by
  decide +kernel

private theorem coeff11Row15 : ∀ b : Fin 32, coeff11 15 b = gramCoefficient terms11 15 b := by
  decide +kernel

private theorem coeff11Row16 : ∀ b : Fin 32, coeff11 16 b = gramCoefficient terms11 16 b := by
  decide +kernel

private theorem coeff11Row17 : ∀ b : Fin 32, coeff11 17 b = gramCoefficient terms11 17 b := by
  decide +kernel

private theorem coeff11Row18 : ∀ b : Fin 32, coeff11 18 b = gramCoefficient terms11 18 b := by
  decide +kernel

private theorem coeff11Row19 : ∀ b : Fin 32, coeff11 19 b = gramCoefficient terms11 19 b := by
  decide +kernel

private theorem coeff11Row20 : ∀ b : Fin 32, coeff11 20 b = gramCoefficient terms11 20 b := by
  decide +kernel

private theorem coeff11Row21 : ∀ b : Fin 32, coeff11 21 b = gramCoefficient terms11 21 b := by
  decide +kernel

private theorem coeff11Row22 : ∀ b : Fin 32, coeff11 22 b = gramCoefficient terms11 22 b := by
  decide +kernel

private theorem coeff11Row23 : ∀ b : Fin 32, coeff11 23 b = gramCoefficient terms11 23 b := by
  decide +kernel

private theorem coeff11Row24 : ∀ b : Fin 32, coeff11 24 b = gramCoefficient terms11 24 b := by
  decide +kernel

private theorem coeff11Row25 : ∀ b : Fin 32, coeff11 25 b = gramCoefficient terms11 25 b := by
  decide +kernel

private theorem coeff11Row26 : ∀ b : Fin 32, coeff11 26 b = gramCoefficient terms11 26 b := by
  decide +kernel

private theorem coeff11Row27 : ∀ b : Fin 32, coeff11 27 b = gramCoefficient terms11 27 b := by
  decide +kernel

private theorem coeff11Row28 : ∀ b : Fin 32, coeff11 28 b = gramCoefficient terms11 28 b := by
  decide +kernel

private theorem coeff11Row29 : ∀ b : Fin 32, coeff11 29 b = gramCoefficient terms11 29 b := by
  decide +kernel

private theorem coeff11Row30 : ∀ b : Fin 32, coeff11 30 b = gramCoefficient terms11 30 b := by
  decide +kernel

private theorem coeff11Row31 : ∀ b : Fin 32, coeff11 31 b = gramCoefficient terms11 31 b := by
  decide +kernel

private theorem coeff11_eq : coeff11 = gramCoefficient terms11 := by
  funext a b
  fin_cases a <;> first | exact coeff11Row0 b | exact coeff11Row1 b | exact coeff11Row2 b | exact coeff11Row3 b | exact coeff11Row4 b | exact coeff11Row5 b | exact coeff11Row6 b | exact coeff11Row7 b | exact coeff11Row8 b | exact coeff11Row9 b | exact coeff11Row10 b | exact coeff11Row11 b | exact coeff11Row12 b | exact coeff11Row13 b | exact coeff11Row14 b | exact coeff11Row15 b | exact coeff11Row16 b | exact coeff11Row17 b | exact coeff11Row18 b | exact coeff11Row19 b | exact coeff11Row20 b | exact coeff11Row21 b | exact coeff11Row22 b | exact coeff11Row23 b | exact coeff11Row24 b | exact coeff11Row25 b | exact coeff11Row26 b | exact coeff11Row27 b | exact coeff11Row28 b | exact coeff11Row29 b | exact coeff11Row30 b | exact coeff11Row31 b

def score11 (word : ℕ) : ℤ := gramBlockExec 25 1 (matrix 6 word) (roots2_1 _) coeff11

private theorem score11_eq (word : ℕ) : score11 word =
    cachedGroupedScoreExec (matrix 6 word) [⟨g11, roots2_1 _⟩] := by
  unfold score11 g11
  rw [coeff11_eq, gramBlockExec_eq (lo := 80) (hi := 84)]

def groups : List (RootedRowGroup 25 6 80 84) := [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]
def cached (B : AdjMatrix 6) : List (CachedRootGroup B 25 80 84) := [⟨g0, roots4_1 B⟩, ⟨g1, roots4_12 B⟩, ⟨g2, roots4_11 B⟩, ⟨g3, roots4_30 B⟩, ⟨g4, roots2_0 B⟩, ⟨g5, roots2_1 B⟩, ⟨g6, roots3_3 B⟩, ⟨g7, roots3_1 B⟩, ⟨g8, roots4_3 B⟩, ⟨g9, roots4_0 B⟩, ⟨g10, roots4_13 B⟩, ⟨g11, roots2_1 B⟩]

def computedScore (word : ℕ) : ℤ := score0 word + score1 word + score2 word + score3 word + score4 word + score5 word + score6 word + score7 word + score8 word + score9 word + score10 word + score11 word

theorem computedScore_eq (word : ℕ) : computedScore word =
    certifiedScore ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow))
      (matrix 6 word) := by
  calc
    _ = cachedGroupedScoreExec (matrix 6 word) (cached (matrix 6 word)) := by
      simp [computedScore, score0, score1, score2, score3, score4_eq, score5, score6, score7, score8, score9, score10, score11_eq, cached, cachedGroupedScoreExec, add_assoc]
    _ = _ := by rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq]; rfl

end Erdos23Certificate80To84
