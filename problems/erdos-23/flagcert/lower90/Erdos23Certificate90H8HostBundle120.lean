import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost120Pairs
import Erdos23Certificate90H8CoreHost120Grams
import Erdos23Certificate90H8WideWindow120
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
import Erdos23Certificate90H8CoreHost121Pairs
import Erdos23Certificate90H8CoreHost121Grams
import Erdos23Certificate90H8CoreHost122Pairs
import Erdos23Certificate90H8CoreHost122Grams
import Erdos23Certificate90H8CoreHost123Pairs
import Erdos23Certificate90H8CoreHost123Grams
import Erdos23Certificate90H8CoreHost124Pairs
import Erdos23Certificate90H8CoreHost124Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked120 : score (matrix 8 0x4008713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host120 = matrix 8 0x4008713 :=
    Erdos23Certificate90H8.padded_eq 0x4008713 Erdos23Certificate90H8Core.padding120 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host120 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host120 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags120_2, Erdos23Certificate90H8Core.tagOK120_2, Erdos23Certificate90H8Core.tagLabel120_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host120 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags120_3, Erdos23Certificate90H8Core.tagOK120_3, Erdos23Certificate90H8Core.tagLabel120_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host120 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags120_4, Erdos23Certificate90H8Core.tagOK120_4, Erdos23Certificate90H8Core.tagLabel120_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host120 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags120_5, Erdos23Certificate90H8Core.tagOK120_5, Erdos23Certificate90H8Core.tagLabel120_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host120 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags120_6, Erdos23Certificate90H8Core.tagOK120_6, Erdos23Certificate90H8Core.tagLabel120_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host120 = 797421994918383346541568000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host120 tags4 tags5).trans Erdos23Certificate90H8Core.number120_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host120 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_5 Erdos23Certificate90H8Core.tagOK120_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host120 tags5).trans (hs.trans Erdos23Certificate90H8Core.number120_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host120 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host120 tags6).trans Erdos23Certificate90H8Core.number120_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host120 = -2654886600932976872985600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host120 tags6).trans Erdos23Certificate90H8Core.number120_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host120 = 168378960185540289884160000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host120 tags6).trans Erdos23Certificate90H8Core.number120_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host120 = -255003187775162785136640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host120 tags6).trans Erdos23Certificate90H8Core.number120_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host120 = 803049291091026566737920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host120 tags6).trans Erdos23Certificate90H8Core.number120_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host120 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host120 tags6).trans Erdos23Certificate90H8Core.number120_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host120 = -183731447099864514755447677854720000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host120 tags6).trans Erdos23Certificate90H8Core.number120_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host120 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host120 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host120 = -675097540230193796744258542164357120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host120 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host120 = -69193711955784798823142311310131200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host120 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host120 = 624064094297779251959809490918338560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host120 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host120 = -46511561564293015495583874376704000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host120 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host120 = -37919362079115183695237105215334400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host120 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host120 = -21926401612366249030802968403251200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host120 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host120 = 446392222043287166640448419820584960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host120 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host120 = 14038875681083483239948994957045760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host120 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host120 = -27982760726710398573495650014156800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host120 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host120 = 160897905776572952794596974577254400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host120 Erdos23Certificate90H8Core.tags120_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host120 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number120_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host120 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host120 = 957746210598207750220016675481907200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost120
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host120 = -263019384586807221739573583523840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host120).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked121 : score (matrix 8 0xc008713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host121 = matrix 8 0xc008713 :=
    Erdos23Certificate90H8.padded_eq 0xc008713 Erdos23Certificate90H8Core.padding121 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host121 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host121 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags121_2, Erdos23Certificate90H8Core.tagOK121_2, Erdos23Certificate90H8Core.tagLabel121_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host121 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags121_3, Erdos23Certificate90H8Core.tagOK121_3, Erdos23Certificate90H8Core.tagLabel121_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host121 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags121_4, Erdos23Certificate90H8Core.tagOK121_4, Erdos23Certificate90H8Core.tagLabel121_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host121 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags121_5, Erdos23Certificate90H8Core.tagOK121_5, Erdos23Certificate90H8Core.tagLabel121_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host121 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags121_6, Erdos23Certificate90H8Core.tagOK121_6, Erdos23Certificate90H8Core.tagLabel121_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host121 = -608320532415407833663488000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host121 tags4 tags5).trans Erdos23Certificate90H8Core.number121_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host121 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host121 Erdos23Certificate90H8Core.tags121_5 Erdos23Certificate90H8Core.tagOK121_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host121 tags5).trans (hs.trans Erdos23Certificate90H8Core.number121_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host121 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host121 tags6).trans Erdos23Certificate90H8Core.number121_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host121 = -263612527463032808417280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host121 tags6).trans Erdos23Certificate90H8Core.number121_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host121 = -1791056124858462806954497893755904000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host121 tags6).trans Erdos23Certificate90H8Core.number121_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host121 = -30876065744502815907840000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host121 tags6).trans Erdos23Certificate90H8Core.number121_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host121 = 2094220890200849142448509296735232000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host121 tags6).trans Erdos23Certificate90H8Core.number121_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host121 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host121 tags6).trans Erdos23Certificate90H8Core.number121_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host121 = -1708844676349272358240382201856000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host121 tags6).trans Erdos23Certificate90H8Core.number121_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host121 = 785779874518901533530512696310067200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host121 Erdos23Certificate90H8Core.tags121_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host121 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host121 = -1167776667907403270990617626769428480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host121 Erdos23Certificate90H8Core.tags121_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host121 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host121 = -127444480543337066651954274508800000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host121 symm Erdos23Certificate90H8Core.tags121_2 Erdos23Certificate90H8Core.tagOK121_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host121 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host121 = -414417842772001389869364008378081280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host121 Erdos23Certificate90H8Core.tags121_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host121 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host121 = -324508455265987546567723421424599040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host121 Erdos23Certificate90H8Core.tags121_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host121 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host121 = -102206695239120265910726898542284800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host121 symm Erdos23Certificate90H8Core.tags121_3 Erdos23Certificate90H8Core.tagOK121_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host121 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host121 = -232204661375115685288186680601743360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host121 Erdos23Certificate90H8Core.tags121_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host121 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host121 = 113691844608574973651424385390632960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host121 Erdos23Certificate90H8Core.tags121_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host121 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host121 = 100526699319467292034574199152179200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host121 Erdos23Certificate90H8Core.tags121_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host121 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host121 = 117486288461226325160098118205388800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host121 symm Erdos23Certificate90H8Core.tags121_3 Erdos23Certificate90H8Core.tagOK121_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host121 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host121 = 497576283669897846866530054063718400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host121 symm Erdos23Certificate90H8Core.tags121_3 Erdos23Certificate90H8Core.tagOK121_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host121 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number121_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host121 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host121 = 1354588542808712602740672798461817600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost121
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host121 = -262474673091046147597637863660800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host121).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked122 : score (matrix 8 0x10713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host122 = matrix 8 0x10713 :=
    Erdos23Certificate90H8.padded_eq 0x10713 Erdos23Certificate90H8Core.padding122 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host122 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host122 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags122_2, Erdos23Certificate90H8Core.tagOK122_2, Erdos23Certificate90H8Core.tagLabel122_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host122 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags122_3, Erdos23Certificate90H8Core.tagOK122_3, Erdos23Certificate90H8Core.tagLabel122_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host122 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags122_4, Erdos23Certificate90H8Core.tagOK122_4, Erdos23Certificate90H8Core.tagLabel122_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host122 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags122_5, Erdos23Certificate90H8Core.tagOK122_5, Erdos23Certificate90H8Core.tagLabel122_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host122 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags122_6, Erdos23Certificate90H8Core.tagOK122_6, Erdos23Certificate90H8Core.tagLabel122_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host122 = 141253629439206406864896000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host122 tags4 tags5).trans Erdos23Certificate90H8Core.number122_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host122 = -17266360651690106880000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host122 Erdos23Certificate90H8Core.tags122_5 Erdos23Certificate90H8Core.tagOK122_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host122 tags5).trans (hs.trans Erdos23Certificate90H8Core.number122_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host122 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host122 tags6).trans Erdos23Certificate90H8Core.number122_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host122 = -1417107807863460960952320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host122 tags6).trans Erdos23Certificate90H8Core.number122_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host122 = -119211712706790556554240000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host122 tags6).trans Erdos23Certificate90H8Core.number122_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host122 = -653448884281524050227200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host122 tags6).trans Erdos23Certificate90H8Core.number122_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host122 = -382969733268935762611200000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host122 tags6).trans Erdos23Certificate90H8Core.number122_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host122 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host122 tags6).trans Erdos23Certificate90H8Core.number122_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host122 = 1167496463500731756564480000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host122 tags6).trans Erdos23Certificate90H8Core.number122_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host122 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host122 Erdos23Certificate90H8Core.tags122_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host122 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host122 = 365263620451860290812429568533585920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host122 Erdos23Certificate90H8Core.tags122_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host122 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host122 = 12700690851593590571099643804057600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host122 symm Erdos23Certificate90H8Core.tags122_2 Erdos23Certificate90H8Core.tagOK122_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host122 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host122 = -1210624461866466297122935701224448000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host122 Erdos23Certificate90H8Core.tags122_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host122 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host122 = 42006180002683217764161928739819520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host122 Erdos23Certificate90H8Core.tags122_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host122 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host122 = -28153433751366370746324281105203200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host122 symm Erdos23Certificate90H8Core.tags122_3 Erdos23Certificate90H8Core.tagOK122_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host122 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host122 = 759320980893315183671048141784760320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host122 Erdos23Certificate90H8Core.tags122_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host122 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host122 = -187678224614964590029264175084851200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host122 Erdos23Certificate90H8Core.tags122_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host122 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host122 = 3509565300708587259115938731320320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host122 Erdos23Certificate90H8Core.tags122_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host122 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host122 = -10965133499187474603367233907968000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host122 symm Erdos23Certificate90H8Core.tags122_3 Erdos23Certificate90H8Core.tagOK122_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host122 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host122 = 110861186971372964969180817914265600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host122 symm Erdos23Certificate90H8Core.tags122_3 Erdos23Certificate90H8Core.tagOK122_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host122 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number122_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host122 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host122 = 1424750497291028002150388565202924800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost122
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host122 = -262937801886169100050786611736320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host122).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked123 : score (matrix 8 0x810713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host123 = matrix 8 0x810713 :=
    Erdos23Certificate90H8.padded_eq 0x810713 Erdos23Certificate90H8Core.padding123 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host123 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host123 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags123_2, Erdos23Certificate90H8Core.tagOK123_2, Erdos23Certificate90H8Core.tagLabel123_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host123 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags123_3, Erdos23Certificate90H8Core.tagOK123_3, Erdos23Certificate90H8Core.tagLabel123_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host123 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags123_4, Erdos23Certificate90H8Core.tagOK123_4, Erdos23Certificate90H8Core.tagLabel123_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host123 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags123_5, Erdos23Certificate90H8Core.tagOK123_5, Erdos23Certificate90H8Core.tagLabel123_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host123 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags123_6, Erdos23Certificate90H8Core.tagOK123_6, Erdos23Certificate90H8Core.tagLabel123_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host123 = 431829887961325914998784000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host123 tags4 tags5).trans Erdos23Certificate90H8Core.number123_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host123 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host123 Erdos23Certificate90H8Core.tags123_5 Erdos23Certificate90H8Core.tagOK123_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host123 tags5).trans (hs.trans Erdos23Certificate90H8Core.number123_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host123 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host123 tags6).trans Erdos23Certificate90H8Core.number123_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host123 = -857972517620087305497600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host123 tags6).trans Erdos23Certificate90H8Core.number123_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host123 = 209374107975337865978880000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host123 tags6).trans Erdos23Certificate90H8Core.number123_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host123 = -1359952221780068095872000000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host123 tags6).trans Erdos23Certificate90H8Core.number123_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host123 = -291960559279311146864640000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host123 tags6).trans Erdos23Certificate90H8Core.number123_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host123 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host123 tags6).trans Erdos23Certificate90H8Core.number123_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host123 = 9337026819941935994880000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host123 tags6).trans Erdos23Certificate90H8Core.number123_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host123 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host123 Erdos23Certificate90H8Core.tags123_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host123 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host123 = 356642205577184094493937677387223040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host123 Erdos23Certificate90H8Core.tags123_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host123 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host123 = 75673319082184606420084329927475200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host123 symm Erdos23Certificate90H8Core.tags123_2 Erdos23Certificate90H8Core.tagOK123_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host123 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host123 = 269962481735417784597179660551987200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host123 Erdos23Certificate90H8Core.tags123_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host123 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host123 = 145139586403878611283207056156405760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host123 Erdos23Certificate90H8Core.tags123_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host123 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host123 = 21806097242598607743158617957478400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host123 symm Erdos23Certificate90H8Core.tags123_3 Erdos23Certificate90H8Core.tagOK123_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host123 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host123 = 185073277176859789292626333660815360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host123 Erdos23Certificate90H8Core.tags123_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host123 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host123 = -211818267660162259216260218389893120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host123 Erdos23Certificate90H8Core.tags123_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host123 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host123 = 144068374744882963391814955930967040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host123 Erdos23Certificate90H8Core.tags123_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host123 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host123 = 61401456097473043058796635547801600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host123 symm Erdos23Certificate90H8Core.tags123_3 Erdos23Certificate90H8Core.tagOK123_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host123 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host123 = 80286392664979726863319699975372800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host123 symm Erdos23Certificate90H8Core.tags123_3 Erdos23Certificate90H8Core.tagOK123_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host123 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number123_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host123 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host123 = 730846200228448838992293047840812800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost123
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host123 = -263152629115024341538203453553920 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host123).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked124 : score (matrix 8 0x2010713) < 0 := by
  have padded : Erdos23Certificate90H8Core.host124 = matrix 8 0x2010713 :=
    Erdos23Certificate90H8.padded_eq 0x2010713 Erdos23Certificate90H8Core.padding124 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host124 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host124 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags124_2, Erdos23Certificate90H8Core.tagOK124_2, Erdos23Certificate90H8Core.tagLabel124_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host124 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags124_3, Erdos23Certificate90H8Core.tagOK124_3, Erdos23Certificate90H8Core.tagLabel124_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host124 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags124_4, Erdos23Certificate90H8Core.tagOK124_4, Erdos23Certificate90H8Core.tagLabel124_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host124 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags124_5, Erdos23Certificate90H8Core.tagOK124_5, Erdos23Certificate90H8Core.tagLabel124_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host124 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags124_6, Erdos23Certificate90H8Core.tagOK124_6, Erdos23Certificate90H8Core.tagLabel124_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host124 = 268731884814465197131776000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host124 tags4 tags5).trans Erdos23Certificate90H8Core.number124_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host124 = -25899540977535160320000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host124 Erdos23Certificate90H8Core.tags124_5 Erdos23Certificate90H8Core.tagOK124_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host124 tags5).trans (hs.trans Erdos23Certificate90H8Core.number124_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host124 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host124 tags6).trans Erdos23Certificate90H8Core.number124_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host124 = -757886221305641897441280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host124 tags6).trans Erdos23Certificate90H8Core.number124_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host124 = -689892924028518893168640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host124 tags6).trans Erdos23Certificate90H8Core.number124_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host124 = 926442428716030041446400000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host124 tags6).trans Erdos23Certificate90H8Core.number124_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host124 = -365105202285862415139840000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host124 tags6).trans Erdos23Certificate90H8Core.number124_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host124 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host124 tags6).trans Erdos23Certificate90H8Core.number124_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host124 = -655919519936820905104376788574208000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host124 tags6).trans Erdos23Certificate90H8Core.number124_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host124 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host124 Erdos23Certificate90H8Core.tags124_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host124 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host124 = 219354482146435255362838783245465600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host124 Erdos23Certificate90H8Core.tags124_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host124 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host124 = 77668341943978147107898321389158400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host124 symm Erdos23Certificate90H8Core.tags124_2 Erdos23Certificate90H8Core.tagOK124_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host124 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host124 = -451986561089004531985156916623687680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host124 Erdos23Certificate90H8Core.tags124_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host124 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host124 = 119007692950484958884936318131752960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host124 Erdos23Certificate90H8Core.tags124_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host124 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host124 = 48859102563554849676765217410355200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host124 symm Erdos23Certificate90H8Core.tags124_3 Erdos23Certificate90H8Core.tagOK124_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host124 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host124 = 665598966131900288305022156639170560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host124 Erdos23Certificate90H8Core.tags124_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host124 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host124 = 835030321763394071239582373118627840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host124 Erdos23Certificate90H8Core.tags124_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host124 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host124 = 34678580035967134757331346394588160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host124 Erdos23Certificate90H8Core.tags124_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host124 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host124 = 67453916431138222463352237562214400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host124 symm Erdos23Certificate90H8Core.tags124_3 Erdos23Certificate90H8Core.tagOK124_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host124 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host124 = -116822794788446902680208461668352000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host124 symm Erdos23Certificate90H8Core.tags124_3 Erdos23Certificate90H8Core.tagOK124_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host124 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number124_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host124 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host124 = -199575894130203556824569628324422400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost124
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host124 = -262941044686096288169041299336960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host124).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
