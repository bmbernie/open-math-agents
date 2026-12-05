import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost090Pairs
import Erdos23Certificate90H8CoreHost090Grams
import Erdos23Certificate90H8WideWindow090
import Erdos23Certificate90H8CoreHost091Pairs
import Erdos23Certificate90H8CoreHost091Grams
import Erdos23Certificate90H8CoreHost092Pairs
import Erdos23Certificate90H8CoreHost092Grams
import Erdos23Certificate90H8CoreHost093Pairs
import Erdos23Certificate90H8CoreHost093Grams
import Erdos23Certificate90H8CoreHost094Pairs
import Erdos23Certificate90H8CoreHost094Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked90 : score (matrix 8 0x840e113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host90 = matrix 8 0x840e113 :=
    Erdos23Certificate90H8.padded_eq 0x840e113 Erdos23Certificate90H8Core.padding90 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host90 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host90 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags90_2, Erdos23Certificate90H8Core.tagOK90_2, Erdos23Certificate90H8Core.tagLabel90_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host90 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags90_3, Erdos23Certificate90H8Core.tagOK90_3, Erdos23Certificate90H8Core.tagLabel90_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host90 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags90_4, Erdos23Certificate90H8Core.tagOK90_4, Erdos23Certificate90H8Core.tagLabel90_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host90 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags90_5, Erdos23Certificate90H8Core.tagOK90_5, Erdos23Certificate90H8Core.tagLabel90_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host90 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags90_6, Erdos23Certificate90H8Core.tagOK90_6, Erdos23Certificate90H8Core.tagLabel90_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host90 = -1588151208918568974704640000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host90 tags4 tags5).trans Erdos23Certificate90H8Core.number90_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host90 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_5 Erdos23Certificate90H8Core.tagOK90_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host90 tags5).trans (hs.trans Erdos23Certificate90H8Core.number90_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host90 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host90 tags6).trans Erdos23Certificate90H8Core.number90_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host90 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host90 tags6).trans Erdos23Certificate90H8Core.number90_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host90 = 841969893718123648267321975145472000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host90 tags6).trans Erdos23Certificate90H8Core.number90_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host90 = -424253091165757554032640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host90 tags6).trans Erdos23Certificate90H8Core.number90_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host90 = 1803635826369075375790872045450240000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host90 tags6).trans Erdos23Certificate90H8Core.number90_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host90 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host90 tags6).trans Erdos23Certificate90H8Core.number90_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host90 = 405483303804849549201532587005952000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host90 tags6).trans Erdos23Certificate90H8Core.number90_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host90 = -158240268393852752762360278961203200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host90 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host90 = -932720738881494606413303181268500480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host90 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host90 = -93917876064741834980936549135155200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host90 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host90 = 349819334811842311798822969484820480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host90 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host90 = 37838915683440370245426468635320320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host90 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host90 = -75623543035599186289335849773875200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host90 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host90 = -109668885772223600820972394879979520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host90 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host90 = -833985762836086264714399298105487360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host90 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host90 = -61219891989185388998349404017966080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host90 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host90 = 53991150066282172374135361582387200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host90 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host90 = 207397983702705624332657266950144000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host90 Erdos23Certificate90H8Core.tags90_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host90 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number90_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host90 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host90 = 577381788640420933443610898261145600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost90
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host90 = -263070260770178262557383626685440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host90).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked91 : score (matrix 8 0xc00e113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host91 = matrix 8 0xc00e113 :=
    Erdos23Certificate90H8.padded_eq 0xc00e113 Erdos23Certificate90H8Core.padding91 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host91 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host91 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags91_2, Erdos23Certificate90H8Core.tagOK91_2, Erdos23Certificate90H8Core.tagLabel91_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host91 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags91_3, Erdos23Certificate90H8Core.tagOK91_3, Erdos23Certificate90H8Core.tagLabel91_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host91 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags91_4, Erdos23Certificate90H8Core.tagOK91_4, Erdos23Certificate90H8Core.tagLabel91_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host91 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags91_5, Erdos23Certificate90H8Core.tagOK91_5, Erdos23Certificate90H8Core.tagLabel91_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host91 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags91_6, Erdos23Certificate90H8Core.tagOK91_6, Erdos23Certificate90H8Core.tagLabel91_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host91 = -601212804812903925024768000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host91 tags4 tags5).trans Erdos23Certificate90H8Core.number91_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host91 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_5 Erdos23Certificate90H8Core.tagOK91_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host91 tags5).trans (hs.trans Erdos23Certificate90H8Core.number91_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host91 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host91 tags6).trans Erdos23Certificate90H8Core.number91_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host91 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host91 tags6).trans Erdos23Certificate90H8Core.number91_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host91 = 897930325777591310561280000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host91 tags6).trans Erdos23Certificate90H8Core.number91_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host91 = -1480016409182802945701171593675776000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host91 tags6).trans Erdos23Certificate90H8Core.number91_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host91 = 716749054756852541276160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host91 tags6).trans Erdos23Certificate90H8Core.number91_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host91 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host91 tags6).trans Erdos23Certificate90H8Core.number91_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host91 = 5468317067280313001226240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host91 tags6).trans Erdos23Certificate90H8Core.number91_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host91 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host91 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host91 = -2615675362117976429855603353323601920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host91 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host91 = -93568824625986619529500533768192000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host91 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host91 = 518031053900701825905605604433305600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host91 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host91 = 242849635584316043906267910156165120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host91 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host91 = 69273840670372315483486911395942400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host91 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host91 = -590233645959475252697421739311144960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host91 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host91 = 302234311089691074684058471663288320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host91 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host91 = -51176293980661358518523479420815360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host91 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host91 = -167761187369165470143408666525388800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host91 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host91 = -493010256117181538649838072135680000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host91 Erdos23Certificate90H8Core.tags91_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host91 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number91_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host91 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host91 = -2122993414537387504804029309828595200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost91
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host91 = -262909643702931881165850340492800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host91).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked92 : score (matrix 8 0x36113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host92 = matrix 8 0x36113 :=
    Erdos23Certificate90H8.padded_eq 0x36113 Erdos23Certificate90H8Core.padding92 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host92 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host92 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags92_2, Erdos23Certificate90H8Core.tagOK92_2, Erdos23Certificate90H8Core.tagLabel92_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host92 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags92_3, Erdos23Certificate90H8Core.tagOK92_3, Erdos23Certificate90H8Core.tagLabel92_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host92 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags92_4, Erdos23Certificate90H8Core.tagOK92_4, Erdos23Certificate90H8Core.tagLabel92_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host92 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags92_5, Erdos23Certificate90H8Core.tagOK92_5, Erdos23Certificate90H8Core.tagLabel92_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host92 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags92_6, Erdos23Certificate90H8Core.tagOK92_6, Erdos23Certificate90H8Core.tagLabel92_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host92 = 1711818560993695951104000000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host92 tags4 tags5).trans Erdos23Certificate90H8Core.number92_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host92 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_5 Erdos23Certificate90H8Core.tagOK92_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host92 tags5).trans (hs.trans Erdos23Certificate90H8Core.number92_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host92 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host92 tags6).trans Erdos23Certificate90H8Core.number92_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host92 = 191222495259251634984960000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host92 tags6).trans Erdos23Certificate90H8Core.number92_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host92 = 375457166125396791760660389064704000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host92 tags6).trans Erdos23Certificate90H8Core.number92_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host92 = -255003187775162785136640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host92 tags6).trans Erdos23Certificate90H8Core.number92_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host92 = -57330361967241285457920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host92 tags6).trans Erdos23Certificate90H8Core.number92_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host92 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host92 tags6).trans Erdos23Certificate90H8Core.number92_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host92 = -400102334878179793305600000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host92 tags6).trans Erdos23Certificate90H8Core.number92_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host92 = 331944363648804589714920979037122560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host92 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host92 = -41391793535523442098300685575290880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host92 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host92 = -66672079433242832551027951573401600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host92 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host92 = -996576253528496231775942893374525440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host92 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host92 = 140395416152875991369196493273989120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host92 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host92 = 34042634671828192245645353594265600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host92 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host92 = -475403654075081917440366633974538240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host92 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host92 = 902857698928353005075610260135976960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host92 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host92 = 311952829187984901523253422917335040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host92 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host92 = -169212456342133229017414490213376000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host92 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host92 = 329842247461470057547009147650048000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host92 Erdos23Certificate90H8Core.tags92_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host92 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number92_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host92 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host92 = -1915586762717957830239149740104652800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost92
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host92 = -262980031210437777106349142343680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host92).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked93 : score (matrix 8 0x236113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host93 = matrix 8 0x236113 :=
    Erdos23Certificate90H8.padded_eq 0x236113 Erdos23Certificate90H8Core.padding93 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host93 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host93 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags93_2, Erdos23Certificate90H8Core.tagOK93_2, Erdos23Certificate90H8Core.tagLabel93_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host93 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags93_3, Erdos23Certificate90H8Core.tagOK93_3, Erdos23Certificate90H8Core.tagLabel93_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host93 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags93_4, Erdos23Certificate90H8Core.tagOK93_4, Erdos23Certificate90H8Core.tagLabel93_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host93 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags93_5, Erdos23Certificate90H8Core.tagOK93_5, Erdos23Certificate90H8Core.tagLabel93_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host93 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags93_6, Erdos23Certificate90H8Core.tagOK93_6, Erdos23Certificate90H8Core.tagLabel93_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host93 = -16769076316992876957696000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host93 tags4 tags5).trans Erdos23Certificate90H8Core.number93_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host93 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_5 Erdos23Certificate90H8Core.tagOK93_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host93 tags5).trans (hs.trans Erdos23Certificate90H8Core.number93_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host93 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host93 tags6).trans Erdos23Certificate90H8Core.number93_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host93 = -131806263731516404208640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host93 tags6).trans Erdos23Certificate90H8Core.number93_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host93 = -192096434783309987589120000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host93 tags6).trans Erdos23Certificate90H8Core.number93_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host93 = -424253091165757554032640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host93 tags6).trans Erdos23Certificate90H8Core.number93_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host93 = -156508692857666158141440000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host93 tags6).trans Erdos23Certificate90H8Core.number93_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host93 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host93 tags6).trans Erdos23Certificate90H8Core.number93_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host93 = 936574654219681760960734205761536000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host93 tags6).trans Erdos23Certificate90H8Core.number93_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host93 = -90374981929006009811806545801615360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host93 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host93 = 674242983863009020462692577015941120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host93 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host93 = -10087033872784956256616725271347200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host93 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host93 = -256996746803822180699108155185745920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host93 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host93 = 321150067800306003853315237753036800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host93 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host93 = 84020686323662581850672607475814400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host93 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host93 = 784412644780656527813943642653736960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host93 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host93 = -66917871659993131100065958069944320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host93 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host93 = -33760345438126260122972242886476800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host93 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host93 = 13903521988791455850573710623641600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host93 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host93 = 152600784367097219842246867874611200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host93 Erdos23Certificate90H8Core.tags93_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host93 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number93_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host93 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host93 = -1587597734254037072604953485108492800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost93
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host93 = -262929469808020890880263165304320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host93).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked94 : score (matrix 8 0x436113) < 0 := by
  have padded : Erdos23Certificate90H8Core.host94 = matrix 8 0x436113 :=
    Erdos23Certificate90H8.padded_eq 0x436113 Erdos23Certificate90H8Core.padding94 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host94 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host94 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags94_2, Erdos23Certificate90H8Core.tagOK94_2, Erdos23Certificate90H8Core.tagLabel94_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host94 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags94_3, Erdos23Certificate90H8Core.tagOK94_3, Erdos23Certificate90H8Core.tagLabel94_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host94 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags94_4, Erdos23Certificate90H8Core.tagOK94_4, Erdos23Certificate90H8Core.tagLabel94_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host94 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags94_5, Erdos23Certificate90H8Core.tagOK94_5, Erdos23Certificate90H8Core.tagLabel94_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host94 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags94_6, Erdos23Certificate90H8Core.tagOK94_6, Erdos23Certificate90H8Core.tagLabel94_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host94 = 866777748514628094498816000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host94 tags4 tags5).trans Erdos23Certificate90H8Core.number94_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host94 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_5 Erdos23Certificate90H8Core.tagOK94_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host94 tags5).trans (hs.trans Erdos23Certificate90H8Core.number94_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host94 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host94 tags6).trans Erdos23Certificate90H8Core.number94_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host94 = -238887010713266517327801973793280000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host94 tags6).trans Erdos23Certificate90H8Core.number94_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host94 = -619555725336462111267840000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host94 tags6).trans Erdos23Certificate90H8Core.number94_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host94 = 655468969590200463667200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host94 tags6).trans Erdos23Certificate90H8Core.number94_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host94 = 274886609014120686105600000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host94 tags6).trans Erdos23Certificate90H8Core.number94_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host94 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host94 tags6).trans Erdos23Certificate90H8Core.number94_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host94 = -530398090150648702456320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host94 tags6).trans Erdos23Certificate90H8Core.number94_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host94 = 77555844307150788569503601322178560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host94 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host94 = -243298223055861319815678721623767040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host94 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host94 = -59207105200805331942202880945356800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host94 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host94 = -73927409922899951995174715099136000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host94 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host94 = -129553583562481781776451752125480960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host94 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host94 = -39509144050489029742890228382310400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host94 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host94 = -241711192490275945672598591287234560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host94 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host94 = 344536318525414515167213117474918400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host94 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host94 = 15511920950554185801500800444892160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host94 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host94 = -37365007500159728386390685426534400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host94 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host94 = 103856223846799917344676067246080000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host94 Erdos23Certificate90H8Core.tags94_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host94 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number94_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host94 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host94 = -164293282587164494976448798756902400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost94
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host94 = -262828355343523725288760951933440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host94).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
