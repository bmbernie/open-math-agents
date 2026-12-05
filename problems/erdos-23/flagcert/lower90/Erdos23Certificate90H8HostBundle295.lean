import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreQuad54Proof
import Erdos23Certificate90H8CoreQuad53Proof
import Erdos23Certificate90H8CoreBoost51Proof
import Erdos23Certificate90H8CoreHalf50Proof
import Erdos23Certificate90H8CoreBoost49Proof
import Erdos23Certificate90H8CoreQuad48Proof
import Erdos23Certificate90H8CoreBoost47Proof
import Erdos23Certificate90H8CoreHalf46Proof
import Erdos23Certificate90H8CoreQuad44Proof
import Erdos23Certificate90H8CoreBoost41Proof
import Erdos23Certificate90H8CoreBoost38Proof
import Erdos23Certificate90H8CoreHost295Pairs
import Erdos23Certificate90H8CoreHost295Grams
import Erdos23Certificate90H8WideWindow285
import Erdos23Certificate90H8CoreHost296Pairs
import Erdos23Certificate90H8CoreHost296Grams
import Erdos23Certificate90H8CoreHost297Pairs
import Erdos23Certificate90H8CoreHost297Grams
import Erdos23Certificate90H8CoreHost298Pairs
import Erdos23Certificate90H8CoreHost298Grams
import Erdos23Certificate90H8CoreHost299Pairs
import Erdos23Certificate90H8CoreHost299Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked295 : score (matrix 8 0x5001b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host295 = matrix 8 0x5001b3 :=
    Erdos23Certificate90H8.padded_eq 0x5001b3 Erdos23Certificate90H8Core.padding295 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host295 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host295 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags295_2, Erdos23Certificate90H8Core.tagOK295_2, Erdos23Certificate90H8Core.tagLabel295_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host295 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags295_3, Erdos23Certificate90H8Core.tagOK295_3, Erdos23Certificate90H8Core.tagLabel295_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host295 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags295_4, Erdos23Certificate90H8Core.tagOK295_4, Erdos23Certificate90H8Core.tagLabel295_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host295 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags295_5, Erdos23Certificate90H8Core.tagOK295_5, Erdos23Certificate90H8Core.tagLabel295_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host295 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags295_6, Erdos23Certificate90H8Core.tagOK295_6, Erdos23Certificate90H8Core.tagLabel295_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host295 = 865389067368515450449920000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host295 tags4 tags5).trans Erdos23Certificate90H8Core.number295_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host295 = 94964983584295587840000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host295 Erdos23Certificate90H8Core.tags295_5 Erdos23Certificate90H8Core.tagOK295_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host295 tags5).trans (hs.trans Erdos23Certificate90H8Core.number295_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host295 = -1384701936492127592908800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host295 tags6).trans Erdos23Certificate90H8Core.number295_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host295 = -3718381906898177549377735573194240000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host295 tags6).trans Erdos23Certificate90H8Core.number295_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host295 = -326016355752752123289600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host295 tags6).trans Erdos23Certificate90H8Core.number295_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host295 = 1640293293315223380748818260560896000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host295 tags6).trans Erdos23Certificate90H8Core.number295_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host295 = 1196949020954007108252661312596480000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host295 tags6).trans Erdos23Certificate90H8Core.number295_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host295 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host295 tags6).trans Erdos23Certificate90H8Core.number295_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host295 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host295 tags6).trans Erdos23Certificate90H8Core.number295_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host295 = 725417676112907806005007124905789440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host295 Erdos23Certificate90H8Core.tags295_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host295 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host295 = -219451563607444340362130147997081600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host295 Erdos23Certificate90H8Core.tags295_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host295 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host295 = -9255175082450057365784504465817600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host295 symm Erdos23Certificate90H8Core.tags295_2 Erdos23Certificate90H8Core.tagOK295_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host295 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host295 = -460571117953015107758257911415848960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host295 Erdos23Certificate90H8Core.tags295_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host295 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host295 = -701959736548525902324008018930380800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host295 Erdos23Certificate90H8Core.tags295_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host295 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host295 = 9869000333490987733950504425164800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host295 symm Erdos23Certificate90H8Core.tags295_3 Erdos23Certificate90H8Core.tagOK295_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host295 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host295 = 539264427018222140293844724610129920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host295 Erdos23Certificate90H8Core.tags295_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host295 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host295 = 1513209315362625415511325099930009600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host295 Erdos23Certificate90H8Core.tags295_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host295 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host295 = 23456199026653353608027383351434240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host295 Erdos23Certificate90H8Core.tags295_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host295 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host295 = 31936193107910353957195263993753600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host295 symm Erdos23Certificate90H8Core.tags295_3 Erdos23Certificate90H8Core.tagOK295_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host295 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host295 = -686609277236844156418588376688230400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host295 symm Erdos23Certificate90H8Core.tags295_3 Erdos23Certificate90H8Core.tagOK295_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host295 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number295_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host295 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host295 = 865935064440091540744424302419014400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost295
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host295 = -262828947393704659730555898927360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host295).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked296 : score (matrix 8 0x41001b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host296 = matrix 8 0x41001b3 :=
    Erdos23Certificate90H8.padded_eq 0x41001b3 Erdos23Certificate90H8Core.padding296 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host296 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host296 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags296_2, Erdos23Certificate90H8Core.tagOK296_2, Erdos23Certificate90H8Core.tagLabel296_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host296 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags296_3, Erdos23Certificate90H8Core.tagOK296_3, Erdos23Certificate90H8Core.tagLabel296_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host296 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags296_4, Erdos23Certificate90H8Core.tagOK296_4, Erdos23Certificate90H8Core.tagLabel296_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host296 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags296_5, Erdos23Certificate90H8Core.tagOK296_5, Erdos23Certificate90H8Core.tagLabel296_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host296 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags296_6, Erdos23Certificate90H8Core.tagOK296_6, Erdos23Certificate90H8Core.tagLabel296_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host296 = 174737840317146936023040000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host296 tags4 tags5).trans Erdos23Certificate90H8Core.number296_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host296 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host296 Erdos23Certificate90H8Core.tags296_5 Erdos23Certificate90H8Core.tagOK296_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host296 tags5).trans (hs.trans Erdos23Certificate90H8Core.number296_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host296 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host296 tags6).trans Erdos23Certificate90H8Core.number296_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host296 = 321318503865470934365738550018048000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host296 tags6).trans Erdos23Certificate90H8Core.number296_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host296 = -4619201258111234746731281236804608000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host296 tags6).trans Erdos23Certificate90H8Core.number296_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host296 = 551240391513932244481517753370624000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host296 tags6).trans Erdos23Certificate90H8Core.number296_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host296 = -1154266723151696051603590452277248000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host296 tags6).trans Erdos23Certificate90H8Core.number296_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host296 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host296 tags6).trans Erdos23Certificate90H8Core.number296_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host296 = -327075424215258082129920000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host296 tags6).trans Erdos23Certificate90H8Core.number296_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host296 = -37980026654195085120030695167180800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host296 Erdos23Certificate90H8Core.tags296_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host296 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host296 = 1706114109820174927984436039461232640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host296 Erdos23Certificate90H8Core.tags296_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host296 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host296 = -7732862111409050745162351024537600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host296 symm Erdos23Certificate90H8Core.tags296_2 Erdos23Certificate90H8Core.tagOK296_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host296 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host296 = 3658263812001063479832461134025011200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host296 Erdos23Certificate90H8Core.tags296_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host296 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host296 = 212977597516746714046892988386058240 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host296 Erdos23Certificate90H8Core.tags296_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host296 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host296 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host296 symm Erdos23Certificate90H8Core.tags296_3 Erdos23Certificate90H8Core.tagOK296_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host296 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host296 = 1001501940011693524281457103036620800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host296 Erdos23Certificate90H8Core.tags296_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host296 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host296 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host296 Erdos23Certificate90H8Core.tags296_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host296 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host296 = 204666745223030883997337269901614080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host296 Erdos23Certificate90H8Core.tags296_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host296 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host296 = -20094317587228711621352837261875200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host296 symm Erdos23Certificate90H8Core.tags296_3 Erdos23Certificate90H8Core.tagOK296_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host296 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host296 = -434476465300187184800771340042240000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host296 symm Erdos23Certificate90H8Core.tags296_3 Erdos23Certificate90H8Core.tagOK296_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host296 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number296_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host296 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host296 = -1277739102123164985399739205179833600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost296
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host296 = -262747192966459218967279558314240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host296).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked297 : score (matrix 8 0x5b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host297 = matrix 8 0x5b3 :=
    Erdos23Certificate90H8.padded_eq 0x5b3 Erdos23Certificate90H8Core.padding297 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host297 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host297 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags297_2, Erdos23Certificate90H8Core.tagOK297_2, Erdos23Certificate90H8Core.tagLabel297_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host297 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags297_3, Erdos23Certificate90H8Core.tagOK297_3, Erdos23Certificate90H8Core.tagLabel297_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host297 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags297_4, Erdos23Certificate90H8Core.tagOK297_4, Erdos23Certificate90H8Core.tagLabel297_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host297 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags297_5, Erdos23Certificate90H8Core.tagOK297_5, Erdos23Certificate90H8Core.tagLabel297_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host297 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags297_6, Erdos23Certificate90H8Core.tagOK297_6, Erdos23Certificate90H8Core.tagLabel297_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host297 = 1427190613177338724442112000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host297 tags4 tags5).trans Erdos23Certificate90H8Core.number297_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host297 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host297 Erdos23Certificate90H8Core.tags297_5 Erdos23Certificate90H8Core.tagOK297_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host297 tags5).trans (hs.trans Erdos23Certificate90H8Core.number297_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host297 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host297 tags6).trans Erdos23Certificate90H8Core.number297_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host297 = 694124285248951986401280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host297 tags6).trans Erdos23Certificate90H8Core.number297_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host297 = -1277596657688193484111479319833600000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host297 tags6).trans Erdos23Certificate90H8Core.number297_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host297 = 155089154565375163768436555077632000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host297 tags6).trans Erdos23Certificate90H8Core.number297_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host297 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host297 tags6).trans Erdos23Certificate90H8Core.number297_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host297 = 264380789102624970209280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host297 tags6).trans Erdos23Certificate90H8Core.number297_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host297 = 2581772028178168287221760000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host297 tags6).trans Erdos23Certificate90H8Core.number297_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host297 = -561008169025375000466746606791905280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host297 Erdos23Certificate90H8Core.tags297_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host297 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host297 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host297 Erdos23Certificate90H8Core.tags297_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host297 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host297 = 40340728943830458395711883893145600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host297 symm Erdos23Certificate90H8Core.tags297_2 Erdos23Certificate90H8Core.tagOK297_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host297 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host297 = 599746889247828997842648293239848960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host297 Erdos23Certificate90H8Core.tags297_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host297 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host297 = -105608488947508700810076700647628800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host297 Erdos23Certificate90H8Core.tags297_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host297 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host297 = 100229800561937364942610257858048000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host297 symm Erdos23Certificate90H8Core.tags297_3 Erdos23Certificate90H8Core.tagOK297_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host297 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host297 = -1873599431034710830351841509630279680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host297 Erdos23Certificate90H8Core.tags297_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host297 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host297 = -759256405596228949167204087338188800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host297 Erdos23Certificate90H8Core.tags297_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host297 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host297 = -25801681775933232271906046667325440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host297 Erdos23Certificate90H8Core.tags297_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host297 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host297 = 322984762576119385628456791178496000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host297 symm Erdos23Certificate90H8Core.tags297_3 Erdos23Certificate90H8Core.tagOK297_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host297 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host297 = 866180463525656957259112599768268800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host297 symm Erdos23Certificate90H8Core.tags297_3 Erdos23Certificate90H8Core.tagOK297_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host297 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number297_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host297 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host297 = -994379035559540754339844589546323200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost297
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host297 = -262975545466325669450479439811840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host297).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked298 : score (matrix 8 0x85b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host298 = matrix 8 0x85b3 :=
    Erdos23Certificate90H8.padded_eq 0x85b3 Erdos23Certificate90H8Core.padding298 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host298 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host298 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags298_2, Erdos23Certificate90H8Core.tagOK298_2, Erdos23Certificate90H8Core.tagLabel298_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host298 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags298_3, Erdos23Certificate90H8Core.tagOK298_3, Erdos23Certificate90H8Core.tagLabel298_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host298 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags298_4, Erdos23Certificate90H8Core.tagOK298_4, Erdos23Certificate90H8Core.tagLabel298_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host298 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags298_5, Erdos23Certificate90H8Core.tagOK298_5, Erdos23Certificate90H8Core.tagLabel298_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host298 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags298_6, Erdos23Certificate90H8Core.tagOK298_6, Erdos23Certificate90H8Core.tagLabel298_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host298 = 893459907417553634543616000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host298 tags4 tags5).trans Erdos23Certificate90H8Core.number298_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host298 = -51799081955070320640000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host298 Erdos23Certificate90H8Core.tags298_5 Erdos23Certificate90H8Core.tagOK298_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host298 tags5).trans (hs.trans Erdos23Certificate90H8Core.number298_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host298 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host298 tags6).trans Erdos23Certificate90H8Core.number298_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host298 = -239841659596970765537280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host298 tags6).trans Erdos23Certificate90H8Core.number298_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host298 = -146137326206714729920119319833600000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host298 tags6).trans Erdos23Certificate90H8Core.number298_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host298 = -842965098448485448032154539835392000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host298 tags6).trans Erdos23Certificate90H8Core.number298_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host298 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host298 tags6).trans Erdos23Certificate90H8Core.number298_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host298 = 209739594562874300897280000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host298 tags6).trans Erdos23Certificate90H8Core.number298_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host298 = 2995493546866511078277120000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host298 tags6).trans Erdos23Certificate90H8Core.number298_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host298 = -1631476710462356761399491564834140160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host298 Erdos23Certificate90H8Core.tags298_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host298 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host298 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host298 Erdos23Certificate90H8Core.tags298_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host298 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host298 = 5383602015688725826562032140288000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host298 symm Erdos23Certificate90H8Core.tags298_2 Erdos23Certificate90H8Core.tagOK298_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host298 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host298 = 265834831709406595998553645556551680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host298 Erdos23Certificate90H8Core.tags298_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host298 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host298 = -376684408578053620665352194024038400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host298 Erdos23Certificate90H8Core.tags298_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host298 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host298 = -93790220895017563909060202132275200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host298 symm Erdos23Certificate90H8Core.tags298_3 Erdos23Certificate90H8Core.tagOK298_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host298 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host298 = 797084123081042842621760292067491840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host298 Erdos23Certificate90H8Core.tags298_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host298 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host298 = 349428673192845866081446829862420480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host298 Erdos23Certificate90H8Core.tags298_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host298 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host298 = 121578352147497623940087014564275200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host298 Erdos23Certificate90H8Core.tags298_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host298 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host298 = -116380903197485498450081338343577600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host298 symm Erdos23Certificate90H8Core.tags298_3 Erdos23Certificate90H8Core.tagOK298_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host298 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host298 = -44164953043157480056758896571187200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host298 symm Erdos23Certificate90H8Core.tags298_3 Erdos23Certificate90H8Core.tagOK298_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host298 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number298_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host298 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host298 = -2095025511977600262063617583654854400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost298
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host298 = -263243367491782487489825038037760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host298).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked299 : score (matrix 8 0x2085b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host299 = matrix 8 0x2085b3 :=
    Erdos23Certificate90H8.padded_eq 0x2085b3 Erdos23Certificate90H8Core.padding299 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host299 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host299 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags299_2, Erdos23Certificate90H8Core.tagOK299_2, Erdos23Certificate90H8Core.tagLabel299_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host299 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags299_3, Erdos23Certificate90H8Core.tagOK299_3, Erdos23Certificate90H8Core.tagLabel299_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host299 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags299_4, Erdos23Certificate90H8Core.tagOK299_4, Erdos23Certificate90H8Core.tagLabel299_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host299 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags299_5, Erdos23Certificate90H8Core.tagOK299_5, Erdos23Certificate90H8Core.tagLabel299_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host299 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags299_6, Erdos23Certificate90H8Core.tagOK299_6, Erdos23Certificate90H8Core.tagLabel299_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host299 = 518305811236883436146688000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host299 tags4 tags5).trans Erdos23Certificate90H8Core.number299_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host299 = -69065442606760427520000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host299 Erdos23Certificate90H8Core.tags299_5 Erdos23Certificate90H8Core.tagOK299_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host299 tags5).trans (hs.trans Erdos23Certificate90H8Core.number299_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host299 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host299 tags6).trans Erdos23Certificate90H8Core.number299_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host299 = 330338733508606125219840000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host299 tags6).trans Erdos23Certificate90H8Core.number299_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host299 = 1024079763214148681779200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host299 tags6).trans Erdos23Certificate90H8Core.number299_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host299 = -3588162395982851792286720000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host299 tags6).trans Erdos23Certificate90H8Core.number299_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host299 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host299 tags6).trans Erdos23Certificate90H8Core.number299_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host299 = -163923583619252007936000000000000000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host299 tags6).trans Erdos23Certificate90H8Core.number299_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host299 = 2758932698334070361241600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host299 tags6).trans Erdos23Certificate90H8Core.number299_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host299 = -3527176856588640401068227439411200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host299 Erdos23Certificate90H8Core.tags299_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host299 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host299 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host299 Erdos23Certificate90H8Core.tags299_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host299 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host299 = -145703652500683864527258749947084800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host299 symm Erdos23Certificate90H8Core.tags299_2 Erdos23Certificate90H8Core.tagOK299_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host299 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host299 = -1847007983735887800163455725092945920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host299 Erdos23Certificate90H8Core.tags299_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host299 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host299 = 436003987428027926474337284326686720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host299 Erdos23Certificate90H8Core.tags299_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host299 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host299 = -42051440453929288498061360677785600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host299 symm Erdos23Certificate90H8Core.tags299_3 Erdos23Certificate90H8Core.tagOK299_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host299 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host299 = 4685329034737582404626467337576816640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host299 Erdos23Certificate90H8Core.tags299_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host299 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host299 = -1613168428487529394573966849430568960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host299 Erdos23Certificate90H8Core.tags299_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host299 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host299 = 388361472828960737128014014943191040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host299 Erdos23Certificate90H8Core.tags299_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host299 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host299 = -175874632082503764966109701384652800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host299 symm Erdos23Certificate90H8Core.tags299_3 Erdos23Certificate90H8Core.tagOK299_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host299 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host299 = -310838792965197674925527050715136000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host299 symm Erdos23Certificate90H8Core.tags299_3 Erdos23Certificate90H8Core.tagOK299_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host299 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number299_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host299 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host299 = -2182290891665729718599360897236128000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost299
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host299 = -262919668634701781381925077018880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host299).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
