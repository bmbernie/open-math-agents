import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost001Pairs
import Erdos23Certificate90H8CoreHost001Grams
import Erdos23Certificate90H8WideWindow000
import Erdos23Certificate90H8CoreHost002Pairs
import Erdos23Certificate90H8CoreHost002Grams
import Erdos23Certificate90H8CoreHost003Pairs
import Erdos23Certificate90H8CoreHost003Grams
import Erdos23Certificate90H8CoreHost004Pairs
import Erdos23Certificate90H8CoreHost004Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked1 : score (matrix 8 0x1) < 0 := by
  have padded : Erdos23Certificate90H8Core.host1 = matrix 8 0x1 :=
    Erdos23Certificate90H8.padded_eq 0x1 Erdos23Certificate90H8Core.padding1 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host1 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host1 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags1_2, Erdos23Certificate90H8Core.tagOK1_2, Erdos23Certificate90H8Core.tagLabel1_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host1 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags1_3, Erdos23Certificate90H8Core.tagOK1_3, Erdos23Certificate90H8Core.tagLabel1_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host1 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags1_4, Erdos23Certificate90H8Core.tagOK1_4, Erdos23Certificate90H8Core.tagLabel1_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host1 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags1_5, Erdos23Certificate90H8Core.tagOK1_5, Erdos23Certificate90H8Core.tagLabel1_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host1 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags1_6, Erdos23Certificate90H8Core.tagOK1_6, Erdos23Certificate90H8Core.tagLabel1_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host1 = 1150346977916424839147520000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host1 tags4 tags5).trans Erdos23Certificate90H8Core.number1_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host1 = 3444638950012176322560000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host1 tags5).trans Erdos23Certificate90H8Core.number1_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host1 = -30423560761052648543692800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host1 tags6).trans Erdos23Certificate90H8Core.number1_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host1 tags6).trans Erdos23Certificate90H8Core.number1_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host1 tags6).trans Erdos23Certificate90H8Core.number1_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host1 tags6).trans Erdos23Certificate90H8Core.number1_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host1 tags6).trans Erdos23Certificate90H8Core.number1_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host1 tags6).trans Erdos23Certificate90H8Core.number1_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host1 tags6).trans Erdos23Certificate90H8Core.number1_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host1 symm tags4).trans Erdos23Certificate90H8Core.number1_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host1 symm tags4).trans Erdos23Certificate90H8Core.number1_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host1 symm tags2).trans Erdos23Certificate90H8Core.number1_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host1 symm tags4).trans Erdos23Certificate90H8Core.number1_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host1 symm tags4).trans Erdos23Certificate90H8Core.number1_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host1 symm tags3).trans Erdos23Certificate90H8Core.number1_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host1 = 18244532559238511814520268716044288000 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host1 symm tags4).trans Erdos23Certificate90H8Core.number1_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host1 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host1 symm tags4).trans Erdos23Certificate90H8Core.number1_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host1 = 3868835227658042823225814619540275200 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host1 symm tags4).trans Erdos23Certificate90H8Core.number1_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host1 = -102035146814950975938158800859136000 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host1 symm tags3).trans Erdos23Certificate90H8Core.number1_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host1 = 11095665396900242724624199680000000 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host1 symm tags3).trans Erdos23Certificate90H8Core.number1_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host1 = -3290612788919419587993600000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host1 = 7096495935519508540985866004314752000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost1
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host1 = -263381045454524460465261279820800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host1).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked2 : score (matrix 8 0x21) < 0 := by
  have padded : Erdos23Certificate90H8Core.host2 = matrix 8 0x21 :=
    Erdos23Certificate90H8.padded_eq 0x21 Erdos23Certificate90H8Core.padding2 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host2 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host2 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags2_2, Erdos23Certificate90H8Core.tagOK2_2, Erdos23Certificate90H8Core.tagLabel2_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host2 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags2_3, Erdos23Certificate90H8Core.tagOK2_3, Erdos23Certificate90H8Core.tagLabel2_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host2 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags2_4, Erdos23Certificate90H8Core.tagOK2_4, Erdos23Certificate90H8Core.tagLabel2_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host2 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags2_5, Erdos23Certificate90H8Core.tagOK2_5, Erdos23Certificate90H8Core.tagLabel2_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host2 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags2_6, Erdos23Certificate90H8Core.tagOK2_6, Erdos23Certificate90H8Core.tagLabel2_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host2 = -1664892998488042601693184000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host2 tags4 tags5).trans Erdos23Certificate90H8Core.number2_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host2 = 1692103343865630474240000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host2 tags5).trans Erdos23Certificate90H8Core.number2_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host2 = -8668507744263614919598080000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host2 tags6).trans Erdos23Certificate90H8Core.number2_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host2 = -5171462026308216426332160000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host2 tags6).trans Erdos23Certificate90H8Core.number2_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host2 tags6).trans Erdos23Certificate90H8Core.number2_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host2 tags6).trans Erdos23Certificate90H8Core.number2_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host2 tags6).trans Erdos23Certificate90H8Core.number2_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host2 tags6).trans Erdos23Certificate90H8Core.number2_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host2 tags6).trans Erdos23Certificate90H8Core.number2_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host2 symm tags4).trans Erdos23Certificate90H8Core.number2_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host2 = 1206411538843702801091965190967705600 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host2 symm tags4).trans Erdos23Certificate90H8Core.number2_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host2 symm tags2).trans Erdos23Certificate90H8Core.number2_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host2 symm tags4).trans Erdos23Certificate90H8Core.number2_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host2 symm tags4).trans Erdos23Certificate90H8Core.number2_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host2 symm tags3).trans Erdos23Certificate90H8Core.number2_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host2 = 14999993646632092473301911058550784000 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host2 symm tags4).trans Erdos23Certificate90H8Core.number2_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host2 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host2 symm tags4).trans Erdos23Certificate90H8Core.number2_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host2 = -499135706542950248612392788485652480 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host2 symm tags4).trans Erdos23Certificate90H8Core.number2_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host2 = -29762507959859589754889016111513600 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host2 symm tags3).trans Erdos23Certificate90H8Core.number2_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host2 = 113332599599575146233850666182246400 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host2 symm tags3).trans Erdos23Certificate90H8Core.number2_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host2 = -2344278351019240947548160000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host2 = 365934830972313730226177863111219200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost2
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host2 = -263374668610108444961025785210880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host2).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked3 : score (matrix 8 0x4021) < 0 := by
  have padded : Erdos23Certificate90H8Core.host3 = matrix 8 0x4021 :=
    Erdos23Certificate90H8.padded_eq 0x4021 Erdos23Certificate90H8Core.padding3 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host3 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host3 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags3_2, Erdos23Certificate90H8Core.tagOK3_2, Erdos23Certificate90H8Core.tagLabel3_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host3 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags3_3, Erdos23Certificate90H8Core.tagOK3_3, Erdos23Certificate90H8Core.tagLabel3_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host3 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags3_4, Erdos23Certificate90H8Core.tagOK3_4, Erdos23Certificate90H8Core.tagLabel3_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host3 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags3_5, Erdos23Certificate90H8Core.tagOK3_5, Erdos23Certificate90H8Core.tagLabel3_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host3 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags3_6, Erdos23Certificate90H8Core.tagOK3_6, Erdos23Certificate90H8Core.tagLabel3_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host3 = -2973759512704001261678592000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host3 tags4 tags5).trans Erdos23Certificate90H8Core.number3_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host3 = 725187147370984488960000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host3 tags5).trans Erdos23Certificate90H8Core.number3_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host3 = -11489726223150012681338880000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host3 tags6).trans Erdos23Certificate90H8Core.number3_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host3 = 4190606037835194502103040000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host3 tags6).trans Erdos23Certificate90H8Core.number3_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host3 tags6).trans Erdos23Certificate90H8Core.number3_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host3 = -1045826994581320753335429216921600000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host3 tags6).trans Erdos23Certificate90H8Core.number3_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host3 tags6).trans Erdos23Certificate90H8Core.number3_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host3 tags6).trans Erdos23Certificate90H8Core.number3_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host3 tags6).trans Erdos23Certificate90H8Core.number3_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host3 symm tags4).trans Erdos23Certificate90H8Core.number3_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host3 = 2033157252173419829921232202234859520 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host3 symm tags4).trans Erdos23Certificate90H8Core.number3_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host3 symm tags2).trans Erdos23Certificate90H8Core.number3_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host3 symm tags4).trans Erdos23Certificate90H8Core.number3_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host3 symm tags4).trans Erdos23Certificate90H8Core.number3_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host3 symm tags3).trans Erdos23Certificate90H8Core.number3_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host3 = 9592894498203484461077912659660308480 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host3 symm tags4).trans Erdos23Certificate90H8Core.number3_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host3 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host3 symm tags4).trans Erdos23Certificate90H8Core.number3_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host3 = 531780622231887975270882678721413120 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host3 symm tags4).trans Erdos23Certificate90H8Core.number3_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host3 = 169893643873353305556051047846707200 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host3 symm tags3).trans Erdos23Certificate90H8Core.number3_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host3 = 393042117275526857153444460999475200 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host3 symm tags3).trans Erdos23Certificate90H8Core.number3_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host3 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host3 = -2127511802170754193292927940519654400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost3
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host3 = -263213642237469603266107978490880 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host3).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked4 : score (matrix 8 0x8004021) < 0 := by
  have padded : Erdos23Certificate90H8Core.host4 = matrix 8 0x8004021 :=
    Erdos23Certificate90H8.padded_eq 0x8004021 Erdos23Certificate90H8Core.padding4 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host4 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host4 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags4_2, Erdos23Certificate90H8Core.tagOK4_2, Erdos23Certificate90H8Core.tagLabel4_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host4 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags4_3, Erdos23Certificate90H8Core.tagOK4_3, Erdos23Certificate90H8Core.tagLabel4_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host4 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags4_4, Erdos23Certificate90H8Core.tagOK4_4, Erdos23Certificate90H8Core.tagLabel4_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host4 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags4_5, Erdos23Certificate90H8Core.tagOK4_5, Erdos23Certificate90H8Core.tagLabel4_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host4 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags4_6, Erdos23Certificate90H8Core.tagOK4_6, Erdos23Certificate90H8Core.tagLabel4_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host4 = -3446461096637355471273984000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host4 tags4 tags5).trans Erdos23Certificate90H8Core.number4_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host4 tags5).trans Erdos23Certificate90H8Core.number4_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host4 tags6).trans Erdos23Certificate90H8Core.number4_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host4 = -8235476393519603474104320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host4 tags6).trans Erdos23Certificate90H8Core.number4_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host4 tags6).trans Erdos23Certificate90H8Core.number4_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host4 = 8960612663405095716007403132313600000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host4 tags6).trans Erdos23Certificate90H8Core.number4_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host4 tags6).trans Erdos23Certificate90H8Core.number4_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host4 tags6).trans Erdos23Certificate90H8Core.number4_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host4 tags6).trans Erdos23Certificate90H8Core.number4_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host4 symm tags4).trans Erdos23Certificate90H8Core.number4_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host4 = 7827905698819307121890080389612994560 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host4 symm tags4).trans Erdos23Certificate90H8Core.number4_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host4 symm tags2).trans Erdos23Certificate90H8Core.number4_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host4 symm tags4).trans Erdos23Certificate90H8Core.number4_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host4 symm tags4).trans Erdos23Certificate90H8Core.number4_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host4 symm tags3).trans Erdos23Certificate90H8Core.number4_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host4 = 2504856164291354709117697280175636480 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host4 symm tags4).trans Erdos23Certificate90H8Core.number4_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host4 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host4 symm tags4).trans Erdos23Certificate90H8Core.number4_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host4 = -2600074029007086799966027656737587200 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host4 symm tags4).trans Erdos23Certificate90H8Core.number4_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host4 = -563178721311343314177070307121561600 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host4 symm tags3).trans Erdos23Certificate90H8Core.number4_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host4 = 936555533092257522109170645624422400 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host4 symm tags3).trans Erdos23Certificate90H8Core.number4_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host4 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host4 = -5385003483944145200620462675377868800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost4
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host4 = -263664811519191017513191510364160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host4).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
