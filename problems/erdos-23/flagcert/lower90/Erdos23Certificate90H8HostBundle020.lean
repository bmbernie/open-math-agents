import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost020Pairs
import Erdos23Certificate90H8CoreHost020Grams
import Erdos23Certificate90H8WideWindow015
import Erdos23Certificate90H8CoreHost021Pairs
import Erdos23Certificate90H8CoreHost021Grams
import Erdos23Certificate90H8CoreHost022Pairs
import Erdos23Certificate90H8CoreHost022Grams
import Erdos23Certificate90H8CoreHost023Pairs
import Erdos23Certificate90H8CoreHost023Grams
import Erdos23Certificate90H8CoreHost024Pairs
import Erdos23Certificate90H8CoreHost024Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked20 : score (matrix 8 0x20461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host20 = matrix 8 0x20461 :=
    Erdos23Certificate90H8.padded_eq 0x20461 Erdos23Certificate90H8Core.padding20 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host20 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host20 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags20_2, Erdos23Certificate90H8Core.tagOK20_2, Erdos23Certificate90H8Core.tagLabel20_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host20 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags20_3, Erdos23Certificate90H8Core.tagOK20_3, Erdos23Certificate90H8Core.tagLabel20_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host20 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags20_4, Erdos23Certificate90H8Core.tagOK20_4, Erdos23Certificate90H8Core.tagLabel20_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host20 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags20_5, Erdos23Certificate90H8Core.tagOK20_5, Erdos23Certificate90H8Core.tagLabel20_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host20 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags20_6, Erdos23Certificate90H8Core.tagOK20_6, Erdos23Certificate90H8Core.tagLabel20_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host20 = -307736440196742525652992000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host20 tags4 tags5).trans Erdos23Certificate90H8Core.number20_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host20 = 146764065539365908480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host20 tags5).trans Erdos23Certificate90H8Core.number20_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host20 = -2434112757122921360640000000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host20 tags6).trans Erdos23Certificate90H8Core.number20_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host20 = 2149823568219859329329351122845696000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host20 tags6).trans Erdos23Certificate90H8Core.number20_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host20 = 1136884438600180220669190421340160000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host20 tags6).trans Erdos23Certificate90H8Core.number20_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host20 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host20 tags6).trans Erdos23Certificate90H8Core.number20_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host20 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host20 tags6).trans Erdos23Certificate90H8Core.number20_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host20 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host20 tags6).trans Erdos23Certificate90H8Core.number20_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host20 = -1778829348944104182190080000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host20 tags6).trans Erdos23Certificate90H8Core.number20_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host20 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host20 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host20 = -71342629538201893812944847957442560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host20 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host20 = 79306916317008943253736993118617600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host20 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host20 = -454611856095622880566522267416883200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host20 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host20 = -156007225278736630283876295591751680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host20 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host20 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host20 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host20 = 4730936119651562929660121841096376320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host20 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host20 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host20 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host20 = 132121534501457997514733034082667520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host20 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host20 = -206054472638797530405675472365926400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host20 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host20 = -42800586108035446419813690723532800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host20 Erdos23Certificate90H8Core.tags20_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host20 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number20_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host20 = -2907000643165605370137600000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host20 = -17604162981337993091327839603737600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost20
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host20 = -263479240670484293699001175756800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host20).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked21 : score (matrix 8 0x820461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host21 = matrix 8 0x820461 :=
    Erdos23Certificate90H8.padded_eq 0x820461 Erdos23Certificate90H8Core.padding21 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host21 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host21 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags21_2, Erdos23Certificate90H8Core.tagOK21_2, Erdos23Certificate90H8Core.tagLabel21_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host21 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags21_3, Erdos23Certificate90H8Core.tagOK21_3, Erdos23Certificate90H8Core.tagLabel21_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host21 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags21_4, Erdos23Certificate90H8Core.tagOK21_4, Erdos23Certificate90H8Core.tagLabel21_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host21 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags21_5, Erdos23Certificate90H8Core.tagOK21_5, Erdos23Certificate90H8Core.tagLabel21_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host21 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags21_6, Erdos23Certificate90H8Core.tagOK21_6, Erdos23Certificate90H8Core.tagLabel21_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host21 = 895925421818534523322368000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host21 tags4 tags5).trans Erdos23Certificate90H8Core.number21_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host21 = -51799081955070320640000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host21 tags5).trans Erdos23Certificate90H8Core.number21_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host21 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host21 tags6).trans Erdos23Certificate90H8Core.number21_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host21 = -2150477224122680237772947807705088000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host21 tags6).trans Erdos23Certificate90H8Core.number21_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host21 = 3679801348382763064721057589378048000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host21 tags6).trans Erdos23Certificate90H8Core.number21_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host21 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host21 tags6).trans Erdos23Certificate90H8Core.number21_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host21 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host21 tags6).trans Erdos23Certificate90H8Core.number21_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host21 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host21 tags6).trans Erdos23Certificate90H8Core.number21_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host21 = -1314370044397949321502720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host21 tags6).trans Erdos23Certificate90H8Core.number21_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host21 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host21 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host21 = 5402525130964651411028601643842662400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host21 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host21 = 146275013028509916179266286891827200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host21 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host21 = 31930672792674031521381095813775360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host21 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host21 = -900269402970068941495260196152115200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host21 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host21 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host21 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host21 = 574117899049788115537361013058805760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host21 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host21 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host21 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host21 = -99623846596501041988277325254584320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host21 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host21 = -491817717192362871371953100622336000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host21 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host21 = -454398854817367708179200368430284800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host21 Erdos23Certificate90H8Core.tags21_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host21 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number21_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host21 = -2938357669058453047633920000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host21 = -2329725290326323517368784760598604800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost21
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host21 = -263645399855945643027929777894400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host21).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked22 : score (matrix 8 0x1020461) < 0 := by
  have padded : Erdos23Certificate90H8Core.host22 = matrix 8 0x1020461 :=
    Erdos23Certificate90H8.padded_eq 0x1020461 Erdos23Certificate90H8Core.padding22 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host22 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host22 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags22_2, Erdos23Certificate90H8Core.tagOK22_2, Erdos23Certificate90H8Core.tagLabel22_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host22 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags22_3, Erdos23Certificate90H8Core.tagOK22_3, Erdos23Certificate90H8Core.tagLabel22_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host22 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags22_4, Erdos23Certificate90H8Core.tagOK22_4, Erdos23Certificate90H8Core.tagLabel22_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host22 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags22_5, Erdos23Certificate90H8Core.tagOK22_5, Erdos23Certificate90H8Core.tagLabel22_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host22 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags22_6, Erdos23Certificate90H8Core.tagOK22_6, Erdos23Certificate90H8Core.tagLabel22_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host22 = -31914906870237350141952000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host22 tags4 tags5).trans Erdos23Certificate90H8Core.number22_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host22 = 120864524561830748160000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host22 tags5).trans Erdos23Certificate90H8Core.number22_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host22 = -3137138414457426029629440000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host22 tags6).trans Erdos23Certificate90H8Core.number22_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host22 = 978022869704698554026485947214848000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host22 tags6).trans Erdos23Certificate90H8Core.number22_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host22 = 1328712378515065061905392445676544000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host22 tags6).trans Erdos23Certificate90H8Core.number22_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host22 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host22 tags6).trans Erdos23Certificate90H8Core.number22_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host22 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host22 tags6).trans Erdos23Certificate90H8Core.number22_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host22 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host22 tags6).trans Erdos23Certificate90H8Core.number22_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host22 = -432122448101509430883008286787584000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host22 tags6).trans Erdos23Certificate90H8Core.number22_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host22 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host22 symm tags4).trans Erdos23Certificate90H8Core.number22_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host22 = -801878113747898699674237728942643200 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host22 symm tags4).trans Erdos23Certificate90H8Core.number22_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host22 = 58776228320527854037188994646016000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host22 Erdos23Certificate90H8Core.tags22_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host22 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number22_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host22 = -717199076886244177470756592435200 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host22 symm tags4).trans Erdos23Certificate90H8Core.number22_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host22 = 274188487457643443617855556576194560 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host22 symm tags4).trans Erdos23Certificate90H8Core.number22_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host22 = 15061573199844497312324054444851200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host22 Erdos23Certificate90H8Core.tags22_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host22 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number22_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host22 = 1170560156900663859636098085383946240 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host22 symm tags4).trans Erdos23Certificate90H8Core.number22_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host22 = 164901581686807658276075021021184000 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host22 symm tags4).trans Erdos23Certificate90H8Core.number22_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host22 = 109860009454919353067096464376524800 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host22 symm tags4).trans Erdos23Certificate90H8Core.number22_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host22 = -297559056766309640481602094571468800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host22 Erdos23Certificate90H8Core.tags22_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host22 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number22_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host22 = -210534904985974670652304175647948800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host22 Erdos23Certificate90H8Core.tags22_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host22 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number22_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host22 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host22 = -928147149463510743308319297448051200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost22
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host22 = -1619064383667751778909817770650022400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host22).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked23 : score (matrix 8 0x861) < 0 := by
  have padded : Erdos23Certificate90H8Core.host23 = matrix 8 0x861 :=
    Erdos23Certificate90H8.padded_eq 0x861 Erdos23Certificate90H8Core.padding23 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host23 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host23 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags23_2, Erdos23Certificate90H8Core.tagOK23_2, Erdos23Certificate90H8Core.tagLabel23_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host23 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags23_3, Erdos23Certificate90H8Core.tagOK23_3, Erdos23Certificate90H8Core.tagLabel23_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host23 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags23_4, Erdos23Certificate90H8Core.tagOK23_4, Erdos23Certificate90H8Core.tagLabel23_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host23 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags23_5, Erdos23Certificate90H8Core.tagOK23_5, Erdos23Certificate90H8Core.tagLabel23_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host23 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags23_6, Erdos23Certificate90H8Core.tagOK23_6, Erdos23Certificate90H8Core.tagLabel23_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host23 = -1693458608299137309966336000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host23 tags4 tags5).trans Erdos23Certificate90H8Core.number23_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host23 = 345327213033802137600000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host23 tags5).trans Erdos23Certificate90H8Core.number23_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host23 = 825424520428058210795520000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host23 tags6).trans Erdos23Certificate90H8Core.number23_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host23 = 5297450812023175418511360000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host23 tags6).trans Erdos23Certificate90H8Core.number23_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host23 = 604019998189790564659200000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host23 tags6).trans Erdos23Certificate90H8Core.number23_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host23 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host23 tags6).trans Erdos23Certificate90H8Core.number23_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host23 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host23 tags6).trans Erdos23Certificate90H8Core.number23_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host23 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host23 tags6).trans Erdos23Certificate90H8Core.number23_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host23 = -406420933200199494635520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host23 tags6).trans Erdos23Certificate90H8Core.number23_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host23 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host23 symm tags4).trans Erdos23Certificate90H8Core.number23_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host23 = -257753104388302856387488284278292480 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host23 symm tags4).trans Erdos23Certificate90H8Core.number23_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host23 = -14361278193727104052444148799897600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host23 Erdos23Certificate90H8Core.tags23_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host23 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number23_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host23 = -563019860463099333972937125900042240 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host23 symm tags4).trans Erdos23Certificate90H8Core.number23_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host23 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host23 symm tags4).trans Erdos23Certificate90H8Core.number23_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host23 = 15061573199844497312324054444851200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host23 Erdos23Certificate90H8Core.tags23_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host23 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number23_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host23 = -4069988620146098907112352009420328960 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host23 symm tags4).trans Erdos23Certificate90H8Core.number23_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host23 = 361447772840779104676058460310056960 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host23 symm tags4).trans Erdos23Certificate90H8Core.number23_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host23 = 116616834530255438905050947721277440 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host23 symm tags4).trans Erdos23Certificate90H8Core.number23_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host23 = 136452487577699561268512659185561600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host23 Erdos23Certificate90H8Core.tags23_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host23 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number23_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host23 = -60317270066757058202955246147993600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host23 Erdos23Certificate90H8Core.tags23_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host23 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number23_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host23 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host23 = -636744979611736873229787051949516800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost23
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host23 = -263442545654003831793744834324480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host23).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked24 : score (matrix 8 0x20861) < 0 := by
  have padded : Erdos23Certificate90H8Core.host24 = matrix 8 0x20861 :=
    Erdos23Certificate90H8.padded_eq 0x20861 Erdos23Certificate90H8Core.padding24 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host24 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host24 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags24_2, Erdos23Certificate90H8Core.tagOK24_2, Erdos23Certificate90H8Core.tagLabel24_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host24 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags24_3, Erdos23Certificate90H8Core.tagOK24_3, Erdos23Certificate90H8Core.tagLabel24_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host24 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags24_4, Erdos23Certificate90H8Core.tagOK24_4, Erdos23Certificate90H8Core.tagLabel24_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host24 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags24_5, Erdos23Certificate90H8Core.tagOK24_5, Erdos23Certificate90H8Core.tagLabel24_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host24 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags24_6, Erdos23Certificate90H8Core.tagOK24_6, Erdos23Certificate90H8Core.tagLabel24_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host24 = -1128626482113338761986048000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host24 tags4 tags5).trans Erdos23Certificate90H8Core.number24_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host24 = 146764065539365908480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host24 tags5).trans Erdos23Certificate90H8Core.number24_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host24 = -3321005685194011451535360000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host24 tags6).trans Erdos23Certificate90H8Core.number24_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host24 = 1862736925709436544373760000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host24 tags6).trans Erdos23Certificate90H8Core.number24_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host24 = 397561370198031719774118508796928000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host24 tags6).trans Erdos23Certificate90H8Core.number24_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host24 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host24 tags6).trans Erdos23Certificate90H8Core.number24_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host24 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host24 tags6).trans Erdos23Certificate90H8Core.number24_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host24 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host24 tags6).trans Erdos23Certificate90H8Core.number24_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host24 = 1374695692984097734013993538828288000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host24 tags6).trans Erdos23Certificate90H8Core.number24_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host24 = 0 := by
    exact (blockEq9 Erdos23Certificate90H8Core.host24 symm tags4).trans Erdos23Certificate90H8Core.number24_Grams0
  have bb10 : block10 Erdos23Certificate90H8Core.host24 = -306371451226622014823014486014750720 := by
    exact (blockEq10 Erdos23Certificate90H8Core.host24 symm tags4).trans Erdos23Certificate90H8Core.number24_Grams1
  have bb11 : block11 Erdos23Certificate90H8Core.host24 = -8191868390973118888340299127193600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host24 Erdos23Certificate90H8Core.tags24_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host24 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number24_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host24 = 753155941909007521520758353653452800 := by
    exact (blockEq12 Erdos23Certificate90H8Core.host24 symm tags4).trans Erdos23Certificate90H8Core.number24_Grams3
  have bb13 : block13 Erdos23Certificate90H8Core.host24 = 0 := by
    exact (blockEq13 Erdos23Certificate90H8Core.host24 symm tags4).trans Erdos23Certificate90H8Core.number24_Grams4
  have bb14 : block14 Erdos23Certificate90H8Core.host24 = 15061573199844497312324054444851200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host24 Erdos23Certificate90H8Core.tags24_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host24 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number24_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host24 = 215944000171082175273705220102225920 := by
    exact (blockEq15 Erdos23Certificate90H8Core.host24 symm tags4).trans Erdos23Certificate90H8Core.number24_Grams6
  have bb16 : block16 Erdos23Certificate90H8Core.host24 = 258136512180074573537282328488079360 := by
    exact (blockEq16 Erdos23Certificate90H8Core.host24 symm tags4).trans Erdos23Certificate90H8Core.number24_Grams7
  have bb17 : block17 Erdos23Certificate90H8Core.host24 = -38901033981506619347209130225510400 := by
    exact (blockEq17 Erdos23Certificate90H8Core.host24 symm tags4).trans Erdos23Certificate90H8Core.number24_Grams8
  have bb18 : block18 Erdos23Certificate90H8Core.host24 = -76069173620636875064101326482995200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host24 Erdos23Certificate90H8Core.tags24_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host24 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number24_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host24 = 54917187609117642434349998741913600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host24 Erdos23Certificate90H8Core.tags24_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host24 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number24_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host24 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host24 = -200070914609741302818922174334899200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost24
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host24 = -263339636771827742703413129610240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host24).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
