import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost005Pairs
import Erdos23Certificate90H8CoreHost005Grams
import Erdos23Certificate90H8WideWindow000
import Erdos23Certificate90H8CoreHost006Pairs
import Erdos23Certificate90H8CoreHost006Grams
import Erdos23Certificate90H8CoreHost007Pairs
import Erdos23Certificate90H8CoreHost007Grams
import Erdos23Certificate90H8CoreHost008Pairs
import Erdos23Certificate90H8CoreHost008Grams
import Erdos23Certificate90H8CoreHost009Pairs
import Erdos23Certificate90H8CoreHost009Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked5 : score (matrix 8 0xc021) < 0 := by
  have padded : Erdos23Certificate90H8Core.host5 = matrix 8 0xc021 :=
    Erdos23Certificate90H8.padded_eq 0xc021 Erdos23Certificate90H8Core.padding5 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host5 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host5 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags5_2, Erdos23Certificate90H8Core.tagOK5_2, Erdos23Certificate90H8Core.tagLabel5_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host5 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags5_3, Erdos23Certificate90H8Core.tagOK5_3, Erdos23Certificate90H8Core.tagLabel5_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host5 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags5_4, Erdos23Certificate90H8Core.tagOK5_4, Erdos23Certificate90H8Core.tagLabel5_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host5 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags5_5, Erdos23Certificate90H8Core.tagOK5_5, Erdos23Certificate90H8Core.tagLabel5_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host5 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags5_6, Erdos23Certificate90H8Core.tagOK5_6, Erdos23Certificate90H8Core.tagLabel5_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host5 = -2674923968575188549660672000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host5 tags4 tags5).trans Erdos23Certificate90H8Core.number5_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host5 = 328060852382112030720000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host5 tags5).trans Erdos23Certificate90H8Core.number5_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host5 = -5235960055719013565091840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host5 tags6).trans Erdos23Certificate90H8Core.number5_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host5 = 7603294370076213213081600000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host5 tags6).trans Erdos23Certificate90H8Core.number5_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host5 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host5 tags6).trans Erdos23Certificate90H8Core.number5_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host5 = -1929412307397456299154010271348736000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host5 tags6).trans Erdos23Certificate90H8Core.number5_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host5 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host5 tags6).trans Erdos23Certificate90H8Core.number5_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host5 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host5 tags6).trans Erdos23Certificate90H8Core.number5_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host5 = -391275306502456805130240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host5 tags6).trans Erdos23Certificate90H8Core.number5_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host5 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host5 symm tags4).trans Erdos23Certificate90H8Core.number5_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host5 = 201016622030825251336019442071040000 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host5 symm tags4).trans Erdos23Certificate90H8Core.number5_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host5 = 6169409802753985164103849672704000 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host5 symm tags2).trans Erdos23Certificate90H8Core.number5_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host5 = 1310878846055876372193918290300190720 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host5 symm tags4).trans Erdos23Certificate90H8Core.number5_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host5 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host5 symm tags4).trans Erdos23Certificate90H8Core.number5_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host5 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host5 symm tags3).trans Erdos23Certificate90H8Core.number5_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host5 = 2125306873752462306554596674499952640 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host5 symm tags4).trans Erdos23Certificate90H8Core.number5_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host5 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host5 symm tags4).trans Erdos23Certificate90H8Core.number5_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host5 = 47234721409235045369441389480611840 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host5 symm tags4).trans Erdos23Certificate90H8Core.number5_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host5 = 5494673344095589460213235096576000 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host5 symm tags3).trans Erdos23Certificate90H8Core.number5_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host5 = -26581488059088479973479174878003200 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host5 symm tags3).trans Erdos23Certificate90H8Core.number5_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host5 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host5 = -1369566686107379755277622252522086400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost5
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host5 = -263443507009660407970817627750400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host5).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked6 : score (matrix 8 0x20c021) < 0 := by
  have padded : Erdos23Certificate90H8Core.host6 = matrix 8 0x20c021 :=
    Erdos23Certificate90H8.padded_eq 0x20c021 Erdos23Certificate90H8Core.padding6 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host6 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host6 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags6_2, Erdos23Certificate90H8Core.tagOK6_2, Erdos23Certificate90H8Core.tagLabel6_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host6 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags6_3, Erdos23Certificate90H8Core.tagOK6_3, Erdos23Certificate90H8Core.tagLabel6_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host6 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags6_4, Erdos23Certificate90H8Core.tagOK6_4, Erdos23Certificate90H8Core.tagLabel6_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host6 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags6_5, Erdos23Certificate90H8Core.tagOK6_5, Erdos23Certificate90H8Core.tagLabel6_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host6 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags6_6, Erdos23Certificate90H8Core.tagOK6_6, Erdos23Certificate90H8Core.tagLabel6_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host6 = -1386811720913783719661568000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host6 tags4 tags5).trans Erdos23Certificate90H8Core.number6_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host6 = 293528131078731816960000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host6 tags5).trans Erdos23Certificate90H8Core.number6_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host6 = -4868225514245842721280000000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host6 tags6).trans Erdos23Certificate90H8Core.number6_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host6 = 5563042308459129533727170689468416000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host6 tags6).trans Erdos23Certificate90H8Core.number6_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host6 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host6 tags6).trans Erdos23Certificate90H8Core.number6_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host6 = -2637943728606913195854453920366592000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host6 tags6).trans Erdos23Certificate90H8Core.number6_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host6 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host6 tags6).trans Erdos23Certificate90H8Core.number6_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host6 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host6 tags6).trans Erdos23Certificate90H8Core.number6_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host6 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host6 tags6).trans Erdos23Certificate90H8Core.number6_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host6 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host6 symm tags4).trans Erdos23Certificate90H8Core.number6_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host6 = 1795026292034182338808835522317578240 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host6 symm tags4).trans Erdos23Certificate90H8Core.number6_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host6 = 73137506514254958089633143445913600 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host6 symm tags2).trans Erdos23Certificate90H8Core.number6_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host6 = -1573759565768354600993501096541388800 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host6 symm tags4).trans Erdos23Certificate90H8Core.number6_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host6 = 568315963663941284081609359060500480 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host6 symm tags4).trans Erdos23Certificate90H8Core.number6_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host6 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host6 symm tags3).trans Erdos23Certificate90H8Core.number6_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host6 = 3839478957566819428317110957032980480 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host6 symm tags4).trans Erdos23Certificate90H8Core.number6_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host6 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host6 symm tags4).trans Erdos23Certificate90H8Core.number6_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host6 = -609412797912715581790079140213002240 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host6 symm tags4).trans Erdos23Certificate90H8Core.number6_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host6 = -164429950362305682872318079946752000 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host6 symm tags3).trans Erdos23Certificate90H8Core.number6_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host6 = -575468145998852665571530264844697600 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host6 symm tags3).trans Erdos23Certificate90H8Core.number6_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host6 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host6 = -316740904977726764345690469126028800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost6
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host6 = -263169469435572384781299713072640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host6).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked7 : score (matrix 8 0x40c021) < 0 := by
  have padded : Erdos23Certificate90H8Core.host7 = matrix 8 0x40c021 :=
    Erdos23Certificate90H8.padded_eq 0x40c021 Erdos23Certificate90H8Core.padding7 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host7 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host7 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags7_2, Erdos23Certificate90H8Core.tagOK7_2, Erdos23Certificate90H8Core.tagLabel7_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host7 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags7_3, Erdos23Certificate90H8Core.tagOK7_3, Erdos23Certificate90H8Core.tagLabel7_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host7 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags7_4, Erdos23Certificate90H8Core.tagOK7_4, Erdos23Certificate90H8Core.tagLabel7_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host7 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags7_5, Erdos23Certificate90H8Core.tagOK7_5, Erdos23Certificate90H8Core.tagLabel7_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host7 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags7_6, Erdos23Certificate90H8Core.tagOK7_6, Erdos23Certificate90H8Core.tagLabel7_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host7 = -2012844978830044138881024000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host7 tags4 tags5).trans Erdos23Certificate90H8Core.number7_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host7 = 0 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host7 tags5).trans Erdos23Certificate90H8Core.number7_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host7 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host7 tags6).trans Erdos23Certificate90H8Core.number7_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host7 = 859426160583781784125440000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host7 tags6).trans Erdos23Certificate90H8Core.number7_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host7 = 632121698868905128181760000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host7 tags6).trans Erdos23Certificate90H8Core.number7_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host7 = 1508283127116573173229438421862400000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host7 tags6).trans Erdos23Certificate90H8Core.number7_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host7 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host7 tags6).trans Erdos23Certificate90H8Core.number7_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host7 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host7 tags6).trans Erdos23Certificate90H8Core.number7_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host7 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host7 tags6).trans Erdos23Certificate90H8Core.number7_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host7 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host7 symm tags4).trans Erdos23Certificate90H8Core.number7_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host7 = 1931789549498158012464326608050401280 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host7 symm tags4).trans Erdos23Certificate90H8Core.number7_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host7 = -14361278193727104052444148799897600 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host7 symm tags2).trans Erdos23Certificate90H8Core.number7_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host7 = 440716664371649147681700492596183040 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host7 symm tags4).trans Erdos23Certificate90H8Core.number7_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host7 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host7 symm tags4).trans Erdos23Certificate90H8Core.number7_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host7 = 15061573199844497312324054444851200 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host7 symm tags3).trans Erdos23Certificate90H8Core.number7_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host7 = -819244962097454150570017862140723200 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host7 symm tags4).trans Erdos23Certificate90H8Core.number7_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host7 = 429434125026514043455952342524477440 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host7 symm tags4).trans Erdos23Certificate90H8Core.number7_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host7 = -52912294763891659211700873338265600 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host7 symm tags4).trans Erdos23Certificate90H8Core.number7_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host7 = -372623548211252234968700426718412800 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host7 symm tags3).trans Erdos23Certificate90H8Core.number7_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host7 = 15798375445268464717162979642572800 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host7 symm tags3).trans Erdos23Certificate90H8Core.number7_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host7 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host7 = -2560907611466077359202047612486374400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost7
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host7 = -263399451752395717830024362787840 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host7).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked8 : score (matrix 8 0x80c021) < 0 := by
  have padded : Erdos23Certificate90H8Core.host8 = matrix 8 0x80c021 :=
    Erdos23Certificate90H8.padded_eq 0x80c021 Erdos23Certificate90H8Core.padding8 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host8 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host8 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags8_2, Erdos23Certificate90H8Core.tagOK8_2, Erdos23Certificate90H8Core.tagLabel8_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host8 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags8_3, Erdos23Certificate90H8Core.tagOK8_3, Erdos23Certificate90H8Core.tagLabel8_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host8 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags8_4, Erdos23Certificate90H8Core.tagOK8_4, Erdos23Certificate90H8Core.tagLabel8_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host8 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags8_5, Erdos23Certificate90H8Core.tagOK8_5, Erdos23Certificate90H8Core.tagLabel8_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host8 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags8_6, Erdos23Certificate90H8Core.tagOK8_6, Erdos23Certificate90H8Core.tagLabel8_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host8 = -2569339640761606258495488000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host8 tags4 tags5).trans Erdos23Certificate90H8Core.number8_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host8 = 146764065539365908480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host8 tags5).trans Erdos23Certificate90H8Core.number8_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host8 = -1660502842597005725767680000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host8 tags6).trans Erdos23Certificate90H8Core.number8_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host8 = 5704528001537883865374720000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host8 tags6).trans Erdos23Certificate90H8Core.number8_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host8 = 1211285007913572461308441943356416000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host8 tags6).trans Erdos23Certificate90H8Core.number8_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host8 = -3517258304809217594472605227155456000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host8 tags6).trans Erdos23Certificate90H8Core.number8_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host8 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host8 tags6).trans Erdos23Certificate90H8Core.number8_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host8 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host8 tags6).trans Erdos23Certificate90H8Core.number8_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host8 = -827163365910119984148480000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host8 tags6).trans Erdos23Certificate90H8Core.number8_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host8 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host8 symm tags4).trans Erdos23Certificate90H8Core.number8_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host8 = -509424652240204291223106102120898560 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host8 symm tags4).trans Erdos23Certificate90H8Core.number8_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host8 = 12338819605507970328207699345408000 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host8 symm tags2).trans Erdos23Certificate90H8Core.number8_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host8 = 1220369756037976368305297248169041920 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host8 symm tags4).trans Erdos23Certificate90H8Core.number8_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host8 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host8 symm tags4).trans Erdos23Certificate90H8Core.number8_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host8 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host8 symm tags3).trans Erdos23Certificate90H8Core.number8_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host8 = 1357640629935617697803918654199644160 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host8 symm tags4).trans Erdos23Certificate90H8Core.number8_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host8 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host8 symm tags4).trans Erdos23Certificate90H8Core.number8_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host8 = -58071957820739741791851145354076160 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host8 symm tags4).trans Erdos23Certificate90H8Core.number8_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host8 = -231580149757169485977318739307212800 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host8 symm tags3).trans Erdos23Certificate90H8Core.number8_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host8 = -80860611486595812337457370228326400 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host8 symm tags3).trans Erdos23Certificate90H8Core.number8_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host8 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host8 = -405851631726913442513602796644761600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost8
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host8 = -207126876539648065127003835740221440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host8).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked9 : score (matrix 8 0x61) < 0 := by
  have padded : Erdos23Certificate90H8Core.host9 = matrix 8 0x61 :=
    Erdos23Certificate90H8.padded_eq 0x61 Erdos23Certificate90H8Core.padding9 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host9 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host9 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags9_2, Erdos23Certificate90H8Core.tagOK9_2, Erdos23Certificate90H8Core.tagLabel9_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host9 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags9_3, Erdos23Certificate90H8Core.tagOK9_3, Erdos23Certificate90H8Core.tagLabel9_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host9 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags9_4, Erdos23Certificate90H8Core.tagOK9_4, Erdos23Certificate90H8Core.tagLabel9_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host9 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags9_5, Erdos23Certificate90H8Core.tagOK9_5, Erdos23Certificate90H8Core.tagLabel9_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host9 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags9_6, Erdos23Certificate90H8Core.tagOK9_6, Erdos23Certificate90H8Core.tagLabel9_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host9 = -2034080741060594705977344000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host9 tags4 tags5).trans Erdos23Certificate90H8Core.number9_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host9 = 811518950629435023360000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host9 tags5).trans Erdos23Certificate90H8Core.number9_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host9 = 5967472742892202877153280000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host9 tags6).trans Erdos23Certificate90H8Core.number9_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host9 = -3279525311692190720839680000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host9 tags6).trans Erdos23Certificate90H8Core.number9_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host9 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host9 tags6).trans Erdos23Certificate90H8Core.number9_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host9 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host9 tags6).trans Erdos23Certificate90H8Core.number9_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host9 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host9 tags6).trans Erdos23Certificate90H8Core.number9_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host9 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host9 tags6).trans Erdos23Certificate90H8Core.number9_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host9 = 705486476234543521351680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host9 tags6).trans Erdos23Certificate90H8Core.number9_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host9 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host9 symm tags4).trans Erdos23Certificate90H8Core.number9_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host9 = 5917636232907681269885843364249600 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host9 symm tags4).trans Erdos23Certificate90H8Core.number9_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host9 = 6169409802753985164103849672704000 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host9 symm tags2).trans Erdos23Certificate90H8Core.number9_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host9 = 1861796358235071672338151502652805120 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host9 symm tags4).trans Erdos23Certificate90H8Core.number9_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host9 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host9 symm tags4).trans Erdos23Certificate90H8Core.number9_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host9 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host9 symm tags3).trans Erdos23Certificate90H8Core.number9_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host9 = -233425798345229289732954750282301440 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host9 symm tags4).trans Erdos23Certificate90H8Core.number9_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host9 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host9 symm tags4).trans Erdos23Certificate90H8Core.number9_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host9 = -19741770473466963373669145355356160 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host9 symm tags4).trans Erdos23Certificate90H8Core.number9_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host9 = 102494946470815229256437992487884800 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host9 symm tags3).trans Erdos23Certificate90H8Core.number9_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host9 = -172843677202340805201898168437964800 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host9 symm tags3).trans Erdos23Certificate90H8Core.number9_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host9 = -3461713205027567929528320000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host9 = -259789523918063160627781402745548800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost9
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host9 = -263507221723585388108278643527680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host9).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
