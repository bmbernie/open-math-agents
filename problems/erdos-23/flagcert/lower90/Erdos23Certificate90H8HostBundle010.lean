import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost010Pairs
import Erdos23Certificate90H8CoreHost010Grams
import Erdos23Certificate90H8WideWindow000
import Erdos23Certificate90H8CoreHost011Pairs
import Erdos23Certificate90H8CoreHost011Grams
import Erdos23Certificate90H8CoreHost012Pairs
import Erdos23Certificate90H8CoreHost012Grams
import Erdos23Certificate90H8CoreHost013Pairs
import Erdos23Certificate90H8CoreHost013Grams
import Erdos23Certificate90H8CoreHost014Pairs
import Erdos23Certificate90H8CoreHost014Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked10 : score (matrix 8 0x461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host10 = matrix 8 0x461 :=
    Erdos23Certificate90H8.padded_eq 0x461 Erdos23Certificate90H8Core.padding10 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host10 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host10 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags10_2, Erdos23Certificate90H8Core.tagOK10_2, Erdos23Certificate90H8Core.tagLabel10_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host10 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags10_3, Erdos23Certificate90H8Core.tagOK10_3, Erdos23Certificate90H8Core.tagLabel10_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host10 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags10_4, Erdos23Certificate90H8Core.tagOK10_4, Erdos23Certificate90H8Core.tagLabel10_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host10 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags10_5, Erdos23Certificate90H8Core.tagOK10_5, Erdos23Certificate90H8Core.tagLabel10_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host10 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags10_6, Erdos23Certificate90H8Core.tagOK10_6, Erdos23Certificate90H8Core.tagLabel10_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host10 = -893552624919274438508544000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host10 tags4 tags5).trans Erdos23Certificate90H8Core.number10_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host10 = 388493114663027404800000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host10 tags5).trans Erdos23Certificate90H8Core.number10_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host10 = -4073566986043563925002240000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host10 tags6).trans Erdos23Certificate90H8Core.number10_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host10 = 1279284928555757805383905344734208000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host10 tags6).trans Erdos23Certificate90H8Core.number10_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host10 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host10 tags6).trans Erdos23Certificate90H8Core.number10_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host10 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host10 tags6).trans Erdos23Certificate90H8Core.number10_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host10 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host10 tags6).trans Erdos23Certificate90H8Core.number10_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host10 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host10 tags6).trans Erdos23Certificate90H8Core.number10_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host10 = -626600251629017678960640000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host10 tags6).trans Erdos23Certificate90H8Core.number10_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host10 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host10 symm tags4).trans Erdos23Certificate90H8Core.number10_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host10 = 1131688724558967486404350837900462080 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host10 symm tags4).trans Erdos23Certificate90H8Core.number10_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host10 = 73137506514254958089633143445913600 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host10 symm tags2).trans Erdos23Certificate90H8Core.number10_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host10 = -1662189663637389520228417177784647680 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host10 symm tags4).trans Erdos23Certificate90H8Core.number10_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host10 = 180727497335954028671964898342686720 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host10 symm tags4).trans Erdos23Certificate90H8Core.number10_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host10 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host10 symm tags3).trans Erdos23Certificate90H8Core.number10_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host10 = 6458470023101770650988505390490316800 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host10 symm tags4).trans Erdos23Certificate90H8Core.number10_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host10 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host10 symm tags4).trans Erdos23Certificate90H8Core.number10_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host10 = 157503974902878299384214669189150720 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host10 symm tags4).trans Erdos23Certificate90H8Core.number10_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host10 = 140645101828909806865834022270822400 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host10 symm tags3).trans Erdos23Certificate90H8Core.number10_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host10 = -99327790930490393570915293259366400 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host10 symm tags3).trans Erdos23Certificate90H8Core.number10_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host10 = -3524427256813263284520960000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host10 = 1069450288680492206699843890931904000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost10
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host10 = -263413830986593503464273738549760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host10).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked11 : score (matrix 8 0x8461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host11 = matrix 8 0x8461 :=
    Erdos23Certificate90H8.padded_eq 0x8461 Erdos23Certificate90H8Core.padding11 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host11 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host11 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags11_2, Erdos23Certificate90H8Core.tagOK11_2, Erdos23Certificate90H8Core.tagLabel11_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host11 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags11_3, Erdos23Certificate90H8Core.tagOK11_3, Erdos23Certificate90H8Core.tagLabel11_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host11 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags11_4, Erdos23Certificate90H8Core.tagOK11_4, Erdos23Certificate90H8Core.tagLabel11_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host11 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags11_5, Erdos23Certificate90H8Core.tagOK11_5, Erdos23Certificate90H8Core.tagLabel11_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host11 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags11_6, Erdos23Certificate90H8Core.tagOK11_6, Erdos23Certificate90H8Core.tagLabel11_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host11 = 1021417534389646535049216000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host11 tags4 tags5).trans Erdos23Certificate90H8Core.number11_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host11 = 146764065539365908480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host11 tags5).trans Erdos23Certificate90H8Core.number11_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host11 = -2051027007941124284037120000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host11 tags6).trans Erdos23Certificate90H8Core.number11_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host11 = 4851004172928593773583075644219392000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host11 tags6).trans Erdos23Certificate90H8Core.number11_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host11 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host11 tags6).trans Erdos23Certificate90H8Core.number11_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host11 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host11 tags6).trans Erdos23Certificate90H8Core.number11_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host11 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host11 tags6).trans Erdos23Certificate90H8Core.number11_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host11 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host11 tags6).trans Erdos23Certificate90H8Core.number11_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host11 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host11 tags6).trans Erdos23Certificate90H8Core.number11_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host11 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host11 symm tags4).trans Erdos23Certificate90H8Core.number11_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host11 = 59702438747828079299076158184652800 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host11 symm tags4).trans Erdos23Certificate90H8Core.number11_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host11 = 11998350452245709985277539837542400 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host11 symm tags2).trans Erdos23Certificate90H8Core.number11_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host11 = 32890789065183550194234628754472960 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host11 symm tags4).trans Erdos23Certificate90H8Core.number11_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host11 = -184401331833377392108930764412600320 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host11 symm tags4).trans Erdos23Certificate90H8Core.number11_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host11 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host11 symm tags3).trans Erdos23Certificate90H8Core.number11_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host11 = -4214203732980628590107721596516352000 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host11 symm tags4).trans Erdos23Certificate90H8Core.number11_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host11 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host11 symm tags4).trans Erdos23Certificate90H8Core.number11_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host11 = -620366968752604080003876344959549440 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host11 symm tags4).trans Erdos23Certificate90H8Core.number11_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host11 = 123378480781653494447229614490316800 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host11 symm tags3).trans Erdos23Certificate90H8Core.number11_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host11 = -429491239992672037974567921195417600 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host11 symm tags3).trans Erdos23Certificate90H8Core.number11_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host11 = -3587141308598958639513600000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host11 = 4839212609132871650433672949977024000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost11
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host11 = -263149061976322274034091620518400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host11).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked12 : score (matrix 8 0x208461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host12 = matrix 8 0x208461 :=
    Erdos23Certificate90H8.padded_eq 0x208461 Erdos23Certificate90H8Core.padding12 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host12 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host12 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags12_2, Erdos23Certificate90H8Core.tagOK12_2, Erdos23Certificate90H8Core.tagLabel12_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host12 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags12_3, Erdos23Certificate90H8Core.tagOK12_3, Erdos23Certificate90H8Core.tagLabel12_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host12 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags12_4, Erdos23Certificate90H8Core.tagOK12_4, Erdos23Certificate90H8Core.tagLabel12_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host12 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags12_5, Erdos23Certificate90H8Core.tagOK12_5, Erdos23Certificate90H8Core.tagLabel12_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host12 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags12_6, Erdos23Certificate90H8Core.tagOK12_6, Erdos23Certificate90H8Core.tagLabel12_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host12 = 3176618480891667848171520000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host12 tags4 tags5).trans Erdos23Certificate90H8Core.number12_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host12 = -94964983584295587840000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host12 tags5).trans Erdos23Certificate90H8Core.number12_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host12 = -28487029838684643072000000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host12 tags6).trans Erdos23Certificate90H8Core.number12_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host12 = -2081229708197640233009352620943360000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host12 tags6).trans Erdos23Certificate90H8Core.number12_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host12 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host12 tags6).trans Erdos23Certificate90H8Core.number12_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host12 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host12 tags6).trans Erdos23Certificate90H8Core.number12_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host12 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host12 tags6).trans Erdos23Certificate90H8Core.number12_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host12 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host12 tags6).trans Erdos23Certificate90H8Core.number12_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host12 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host12 tags6).trans Erdos23Certificate90H8Core.number12_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host12 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host12 symm tags4).trans Erdos23Certificate90H8Core.number12_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host12 = 4835762601918806108252547909245952000 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host12 symm tags4).trans Erdos23Certificate90H8Core.number12_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host12 = -188160634181274456170184269266944000 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host12 symm tags2).trans Erdos23Certificate90H8Core.number12_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host12 = -14037210543202948159234421190156288000 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host12 symm tags4).trans Erdos23Certificate90H8Core.number12_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host12 = 547010524088796928401018997502976000 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host12 symm tags4).trans Erdos23Certificate90H8Core.number12_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host12 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host12 symm tags3).trans Erdos23Certificate90H8Core.number12_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host12 = 2123931931061763908049064024522752000 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host12 symm tags4).trans Erdos23Certificate90H8Core.number12_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host12 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host12 symm tags4).trans Erdos23Certificate90H8Core.number12_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host12 = -1951049875602178263136422487571251200 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host12 symm tags4).trans Erdos23Certificate90H8Core.number12_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host12 = 164263670945664053799493086773760000 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host12 symm tags3).trans Erdos23Certificate90H8Core.number12_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host12 = 524894770426679999140522351067136000 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host12 symm tags3).trans Erdos23Certificate90H8Core.number12_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host12 = -3649855360384653994506240000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host12 = 10658213240505083737171094573990208000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost12
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host12 = -262915153212753983359624835059200 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host12).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked13 : score (matrix 8 0x408461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host13 = matrix 8 0x408461 :=
    Erdos23Certificate90H8.padded_eq 0x408461 Erdos23Certificate90H8Core.padding13 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host13 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host13 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags13_2, Erdos23Certificate90H8Core.tagOK13_2, Erdos23Certificate90H8Core.tagLabel13_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host13 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags13_3, Erdos23Certificate90H8Core.tagOK13_3, Erdos23Certificate90H8Core.tagLabel13_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host13 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags13_4, Erdos23Certificate90H8Core.tagOK13_4, Erdos23Certificate90H8Core.tagLabel13_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host13 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags13_5, Erdos23Certificate90H8Core.tagOK13_5, Erdos23Certificate90H8Core.tagLabel13_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host13 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags13_6, Erdos23Certificate90H8Core.tagOK13_6, Erdos23Certificate90H8Core.tagLabel13_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host13 = 955268689104582197216256000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host13 tags4 tags5).trans Erdos23Certificate90H8Core.number13_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host13 = 112231344235985694720000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host13 tags5).trans Erdos23Certificate90H8Core.number13_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host13 = -2937619171511695791267840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host13 tags6).trans Erdos23Certificate90H8Core.number13_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host13 = -688335758452376813139406030605312000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host13 tags6).trans Erdos23Certificate90H8Core.number13_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host13 = 142092888891247789608960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host13 tags6).trans Erdos23Certificate90H8Core.number13_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host13 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host13 tags6).trans Erdos23Certificate90H8Core.number13_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host13 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host13 tags6).trans Erdos23Certificate90H8Core.number13_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host13 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host13 tags6).trans Erdos23Certificate90H8Core.number13_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host13 = -283818588068642415022080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host13 tags6).trans Erdos23Certificate90H8Core.number13_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host13 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host13 symm tags4).trans Erdos23Certificate90H8Core.number13_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host13 = -28606110907813286920199786718259200 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host13 symm tags4).trans Erdos23Certificate90H8Core.number13_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host13 = 13405024666100123412446084250009600 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host13 symm tags2).trans Erdos23Certificate90H8Core.number13_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host13 = 199557942798114015138070836360929280 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host13 symm tags4).trans Erdos23Certificate90H8Core.number13_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host13 = 104082000164535306699924651117158400 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host13 symm tags4).trans Erdos23Certificate90H8Core.number13_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host13 = 65686671063423288902803048519219200 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host13 symm tags3).trans Erdos23Certificate90H8Core.number13_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host13 = -252760680599412620128074340250050560 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host13 symm tags4).trans Erdos23Certificate90H8Core.number13_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host13 = 1885552395945061890947902305940500480 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host13 symm tags4).trans Erdos23Certificate90H8Core.number13_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host13 = -164593584728266008024258259522775040 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host13 symm tags4).trans Erdos23Certificate90H8Core.number13_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host13 = -72539019561183729887354302565222400 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host13 symm tags3).trans Erdos23Certificate90H8Core.number13_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host13 = -394579845315555942489256950497280000 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host13 symm tags3).trans Erdos23Certificate90H8Core.number13_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host13 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host13 = 1344712815148613104807659082930924800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost13
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host13 = -262987127283195424447661040157440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host13).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked14 : score (matrix 8 0x808461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host14 = matrix 8 0x808461 :=
    Erdos23Certificate90H8.padded_eq 0x808461 Erdos23Certificate90H8Core.padding14 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host14 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host14 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags14_2, Erdos23Certificate90H8Core.tagOK14_2, Erdos23Certificate90H8Core.tagLabel14_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host14 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags14_3, Erdos23Certificate90H8Core.tagOK14_3, Erdos23Certificate90H8Core.tagLabel14_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host14 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags14_4, Erdos23Certificate90H8Core.tagOK14_4, Erdos23Certificate90H8Core.tagLabel14_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host14 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags14_5, Erdos23Certificate90H8Core.tagOK14_5, Erdos23Certificate90H8Core.tagLabel14_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host14 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags14_6, Erdos23Certificate90H8Core.tagOK14_6, Erdos23Certificate90H8Core.tagLabel14_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host14 = 1750937312646827194982400000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host14 tags4 tags5).trans Erdos23Certificate90H8Core.number14_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host14 = 12949770488767580160000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host14 tags5).trans Erdos23Certificate90H8Core.number14_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host14 = -2250245486386335938734080000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host14 tags6).trans Erdos23Certificate90H8Core.number14_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host14 = 1307049519395620099836260280852480000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host14 tags6).trans Erdos23Certificate90H8Core.number14_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host14 = 2453200898921842043147371726252032000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host14 tags6).trans Erdos23Certificate90H8Core.number14_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host14 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host14 tags6).trans Erdos23Certificate90H8Core.number14_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host14 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host14 tags6).trans Erdos23Certificate90H8Core.number14_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host14 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host14 tags6).trans Erdos23Certificate90H8Core.number14_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host14 = -1308301696861032328519680000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host14 tags6).trans Erdos23Certificate90H8Core.number14_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host14 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host14 symm tags4).trans Erdos23Certificate90H8Core.number14_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host14 = -2097200656867098816053682097663180800 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host14 symm tags4).trans Erdos23Certificate90H8Core.number14_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host14 = 18167760254999695149381389510246400 := by
    exact (blockEq11 Erdos23Certificate90H8Core.host14 symm tags2).trans Erdos23Certificate90H8Core.number14_Grams2
  have bb12 : block12 Erdos23Certificate90H8Core.host14 = 2718510147853745779889741110908395520 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host14 symm tags4).trans Erdos23Certificate90H8Core.number14_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host14 = -301507522559378359064925274614251520 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host14 symm tags4).trans Erdos23Certificate90H8Core.number14_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host14 = 0 := by
    exact (blockEq14 Erdos23Certificate90H8Core.host14 symm tags3).trans Erdos23Certificate90H8Core.number14_Grams5
  have bb15 : block15 Erdos23Certificate90H8Core.host14 = -897515833635733127132595108885626880 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host14 symm tags4).trans Erdos23Certificate90H8Core.number14_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host14 = 0 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host14 symm tags4).trans Erdos23Certificate90H8Core.number14_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host14 = -139921885276333810204460825823805440 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host14 symm tags4).trans Erdos23Certificate90H8Core.number14_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host14 = -289513964959610201623166690765721600 := by
    exact (blockEq18 Erdos23Certificate90H8Core.host14 symm tags3).trans Erdos23Certificate90H8Core.number14_Grams9
  have bb19 : block19 Erdos23Certificate90H8Core.host14 = -350921015358300451997722623246336000 := by
    exact (blockEq19 Erdos23Certificate90H8Core.host14 symm tags3).trans Erdos23Certificate90H8Core.number14_Grams10
  have bb20 : block20 Erdos23Certificate90H8Core.host14 = -2938357669058453047633920000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host14 = 2312407119568916684861127194041612800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost14
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host14 = -263201831557002937950919434155520 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host14).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
