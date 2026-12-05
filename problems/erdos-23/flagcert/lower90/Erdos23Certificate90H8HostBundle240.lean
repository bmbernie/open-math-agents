import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost240Pairs
import Erdos23Certificate90H8CoreHost240Grams
import Erdos23Certificate90H8WideWindow240
import Erdos23Certificate90H8CoreHost241Pairs
import Erdos23Certificate90H8CoreHost241Grams
import Erdos23Certificate90H8CoreHost242Pairs
import Erdos23Certificate90H8CoreHost242Grams
import Erdos23Certificate90H8CoreHost243Pairs
import Erdos23Certificate90H8CoreHost243Grams
import Erdos23Certificate90H8CoreHost244Pairs
import Erdos23Certificate90H8CoreHost244Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked240 : score (matrix 8 0x1020873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host240 = matrix 8 0x1020873 :=
    Erdos23Certificate90H8.padded_eq 0x1020873 Erdos23Certificate90H8Core.padding240 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host240 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host240 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags240_2, Erdos23Certificate90H8Core.tagOK240_2, Erdos23Certificate90H8Core.tagLabel240_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host240 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags240_3, Erdos23Certificate90H8Core.tagOK240_3, Erdos23Certificate90H8Core.tagLabel240_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host240 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags240_4, Erdos23Certificate90H8Core.tagOK240_4, Erdos23Certificate90H8Core.tagLabel240_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host240 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags240_5, Erdos23Certificate90H8Core.tagOK240_5, Erdos23Certificate90H8Core.tagLabel240_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host240 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags240_6, Erdos23Certificate90H8Core.tagOK240_6, Erdos23Certificate90H8Core.tagLabel240_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host240 = 852746728131353963077632000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host240 tags4 tags5).trans Erdos23Certificate90H8Core.number240_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host240 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_5 Erdos23Certificate90H8Core.tagOK240_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host240 tags5).trans (hs.trans Erdos23Certificate90H8Core.number240_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host240 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host240 tags6).trans Erdos23Certificate90H8Core.number240_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host240 = -1355765234348938724720640000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host240 tags6).trans Erdos23Certificate90H8Core.number240_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host240 = -115988721066787066122240000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host240 tags6).trans Erdos23Certificate90H8Core.number240_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host240 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host240 tags6).trans Erdos23Certificate90H8Core.number240_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host240 = -347562358383758301020160000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host240 tags6).trans Erdos23Certificate90H8Core.number240_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host240 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host240 tags6).trans Erdos23Certificate90H8Core.number240_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host240 = -291429076806787665715200000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host240 tags6).trans Erdos23Certificate90H8Core.number240_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host240 = 2268767370404845965468131754272686080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host240 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host240 = 716084016541030494526251501619200000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host240 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host240 = 159125558257435639386887059518259200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host240 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host240 = 474961581978439807023695811748823040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host240 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host240 = 19879565420021652749993085519052800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host240 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host240 = 394256180557861140733981725424435200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host240 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host240 = -1072829817768485843247215908972707840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host240 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host240 = -1321426439408390824515743446650716160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host240 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host240 = -371122089095769685639570250631659520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host240 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host240 = 169328485085631874353704233733529600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host240 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host240 = 114245739306093121294283935698124800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host240 Erdos23Certificate90H8Core.tags240_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host240 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number240_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host240 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host240 = -293534906419235366345898325375488000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost240
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host240 = -263417615439818712106824096460800 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host240).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked241 : score (matrix 8 0x2020873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host241 = matrix 8 0x2020873 :=
    Erdos23Certificate90H8.padded_eq 0x2020873 Erdos23Certificate90H8Core.padding241 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host241 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host241 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags241_2, Erdos23Certificate90H8Core.tagOK241_2, Erdos23Certificate90H8Core.tagLabel241_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host241 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags241_3, Erdos23Certificate90H8Core.tagOK241_3, Erdos23Certificate90H8Core.tagLabel241_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host241 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags241_4, Erdos23Certificate90H8Core.tagOK241_4, Erdos23Certificate90H8Core.tagLabel241_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host241 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags241_5, Erdos23Certificate90H8Core.tagOK241_5, Erdos23Certificate90H8Core.tagLabel241_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host241 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags241_6, Erdos23Certificate90H8Core.tagOK241_6, Erdos23Certificate90H8Core.tagLabel241_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host241 = -449696138098666991938560000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host241 tags4 tags5).trans Erdos23Certificate90H8Core.number241_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host241 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_5 Erdos23Certificate90H8Core.tagOK241_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host241 tags5).trans (hs.trans Erdos23Certificate90H8Core.number241_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host241 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host241 tags6).trans Erdos23Certificate90H8Core.number241_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host241 = 2634909447641782611041280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host241 tags6).trans Erdos23Certificate90H8Core.number241_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host241 = -597775404548871393546240000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host241 tags6).trans Erdos23Certificate90H8Core.number241_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host241 = -17717066903997688199078663327232000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host241 tags6).trans Erdos23Certificate90H8Core.number241_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host241 = -343579782267439968983040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host241 tags6).trans Erdos23Certificate90H8Core.number241_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host241 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host241 tags6).trans Erdos23Certificate90H8Core.number241_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host241 = -349814470239567075158674153555968000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host241 tags6).trans Erdos23Certificate90H8Core.number241_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host241 = -94668567482132699471604373376378880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host241 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host241 = 199362869879338795513531812105553920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host241 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host241 = 72443659323685141615089634246656000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host241 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host241 = -389514553728502942043391263664660480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host241 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host241 = -235409417278648566969463255487877120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host241 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host241 = 136745557284150411389469862007961600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host241 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host241 = -318546474237471844471694144743342080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host241 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host241 = -5103116859316162948737672926822400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host241 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host241 = 22357811651011937687684277749775360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host241 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host241 = 104565080636603287072284201427353600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host241 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host241 = -202565533492719298255860310494412800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host241 Erdos23Certificate90H8Core.tags241_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host241 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number241_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host241 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host241 = -213739274891910106872147694991788800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost241
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host241 = -262881820524760619151745031182080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host241).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked242 : score (matrix 8 0x4020873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host242 = matrix 8 0x4020873 :=
    Erdos23Certificate90H8.padded_eq 0x4020873 Erdos23Certificate90H8Core.padding242 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host242 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host242 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags242_2, Erdos23Certificate90H8Core.tagOK242_2, Erdos23Certificate90H8Core.tagLabel242_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host242 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags242_3, Erdos23Certificate90H8Core.tagOK242_3, Erdos23Certificate90H8Core.tagLabel242_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host242 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags242_4, Erdos23Certificate90H8Core.tagOK242_4, Erdos23Certificate90H8Core.tagLabel242_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host242 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags242_5, Erdos23Certificate90H8Core.tagOK242_5, Erdos23Certificate90H8Core.tagLabel242_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host242 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags242_6, Erdos23Certificate90H8Core.tagOK242_6, Erdos23Certificate90H8Core.tagLabel242_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host242 = 754085990398250193159168000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host242 tags4 tags5).trans Erdos23Certificate90H8Core.number242_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host242 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_5 Erdos23Certificate90H8Core.tagOK242_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host242 tags5).trans (hs.trans Erdos23Certificate90H8Core.number242_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host242 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host242 tags6).trans Erdos23Certificate90H8Core.number242_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host242 = 428145275928442300510717241985024000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host242 tags6).trans Erdos23Certificate90H8Core.number242_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host242 = -261058259660790401187840000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host242 tags6).trans Erdos23Certificate90H8Core.number242_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host242 = -127501593887581392568320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host242 tags6).trans Erdos23Certificate90H8Core.number242_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host242 = 10293226359003671086080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host242 tags6).trans Erdos23Certificate90H8Core.number242_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host242 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host242 tags6).trans Erdos23Certificate90H8Core.number242_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host242 = 135569563510897601125074060364800000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host242 tags6).trans Erdos23Certificate90H8Core.number242_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host242 = -112125519442738991938044794798361600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host242 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host242 = 294914975608882419098569291752099840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host242 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host242 = 73247017986830055349787006199398400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host242 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host242 = -64218263791785620675104747334983680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host242 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host242 = 177036292705693535679929680916920320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host242 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host242 = 139153375597421727838176330391603200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host242 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host242 = 128670315585343003933101374383964160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host242 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host242 = -459842717758711669141760175881502720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host242 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host242 = -47554310568385177698572810424460800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host242 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host242 = 43764024009258042935821094670336000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host242 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host242 = -46001641962000152917350595038412800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host242 Erdos23Certificate90H8Core.tags242_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host242 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number242_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host242 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host242 = -1066840701491455812841767282331142400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost242
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host242 = -262950873426668252336325144718080 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host242).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked243 : score (matrix 8 0x80873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host243 = matrix 8 0x80873 :=
    Erdos23Certificate90H8.padded_eq 0x80873 Erdos23Certificate90H8Core.padding243 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host243 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host243 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags243_2, Erdos23Certificate90H8Core.tagOK243_2, Erdos23Certificate90H8Core.tagLabel243_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host243 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags243_3, Erdos23Certificate90H8Core.tagOK243_3, Erdos23Certificate90H8Core.tagLabel243_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host243 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags243_4, Erdos23Certificate90H8Core.tagOK243_4, Erdos23Certificate90H8Core.tagLabel243_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host243 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags243_5, Erdos23Certificate90H8Core.tagOK243_5, Erdos23Certificate90H8Core.tagLabel243_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host243 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags243_6, Erdos23Certificate90H8Core.tagOK243_6, Erdos23Certificate90H8Core.tagLabel243_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host243 = 786629676353201562663936000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host243 tags4 tags5).trans Erdos23Certificate90H8Core.number243_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host243 = 56115672117992847360000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_5 Erdos23Certificate90H8Core.tagOK243_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host243 tags5).trans (hs.trans Erdos23Certificate90H8Core.number243_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host243 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host243 tags6).trans Erdos23Certificate90H8Core.number243_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host243 = 2868551202467854366848000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host243 tags6).trans Erdos23Certificate90H8Core.number243_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host243 = -484570978185587063464993147656192000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host243 tags6).trans Erdos23Certificate90H8Core.number243_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host243 = -148939914983723396628480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host243 tags6).trans Erdos23Certificate90H8Core.number243_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host243 = -231854249799566258135040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host243 tags6).trans Erdos23Certificate90H8Core.number243_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host243 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host243 tags6).trans Erdos23Certificate90H8Core.number243_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host243 = -707560351305762561236297076777984000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host243 tags6).trans Erdos23Certificate90H8Core.number243_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host243 = -23602879939148573552736786894136320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host243 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host243 = 26522412296455561936608126152110080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host243 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host243 = 12275206836567495718507657283174400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host243 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host243 = -678791110276005757396236865883750400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host243 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host243 = -137243730174901726014245270655129600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host243 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host243 = -14156196178773310545005292006144000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host243 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host243 = -191478163767719219936972412080578560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host243 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host243 = -579822489453368137796579597953167360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host243 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host243 = -45430572241387503969674020437895680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host243 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host243 = 72207112088803866013387612966809600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host243 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host243 = -55974026549294498172684562985779200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host243 Erdos23Certificate90H8Core.tags243_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host243 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number243_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host243 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host243 = -523139588762678860945669593688915200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost243
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host243 = -262969457041167254175230617578240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host243).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked244 : score (matrix 8 0x2080873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host244 = matrix 8 0x2080873 :=
    Erdos23Certificate90H8.padded_eq 0x2080873 Erdos23Certificate90H8Core.padding244 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host244 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host244 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags244_2, Erdos23Certificate90H8Core.tagOK244_2, Erdos23Certificate90H8Core.tagLabel244_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host244 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags244_3, Erdos23Certificate90H8Core.tagOK244_3, Erdos23Certificate90H8Core.tagLabel244_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host244 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags244_4, Erdos23Certificate90H8Core.tagOK244_4, Erdos23Certificate90H8Core.tagLabel244_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host244 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags244_5, Erdos23Certificate90H8Core.tagOK244_5, Erdos23Certificate90H8Core.tagLabel244_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host244 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags244_6, Erdos23Certificate90H8Core.tagOK244_6, Erdos23Certificate90H8Core.tagLabel244_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host244 = 284721483995762712256512000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host244 tags4 tags5).trans Erdos23Certificate90H8Core.number244_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host244 = 47482491792147793920000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_5 Erdos23Certificate90H8Core.tagOK244_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host244 tags5).trans (hs.trans Erdos23Certificate90H8Core.number244_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host244 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host244 tags6).trans Erdos23Certificate90H8Core.number244_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host244 = 1430269805875780996600320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host244 tags6).trans Erdos23Certificate90H8Core.number244_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host244 = 160687370945525264323848419636736000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host244 tags6).trans Erdos23Certificate90H8Core.number244_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host244 = -410352475866616637544960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host244 tags6).trans Erdos23Certificate90H8Core.number244_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host244 = -430696676827078783672320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host244 tags6).trans Erdos23Certificate90H8Core.number244_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host244 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host244 tags6).trans Erdos23Certificate90H8Core.number244_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host244 = -133896928354632927490135283675136000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host244 tags6).trans Erdos23Certificate90H8Core.number244_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host244 = 135707853190853700177266733379430400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host244 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host244 = 445300699184849127836597322119270400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host244 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host244 = 75500628263117124322360638003609600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host244 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host244 = -10677257951672500160427570278338560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host244 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host244 = -145859847599174068935447786122711040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host244 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host244 = -7785026741740878106031811071692800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host244 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host244 = -468717104377263865081367558401781760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host244 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host244 = 55539913448049072742164753257840640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host244 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host244 = 57243988858915667273768644171944960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host244 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host244 = -139351361775267099485859112760371200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host244 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host244 = -315559051451330794636972989579264000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host244 Erdos23Certificate90H8Core.tags244_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host244 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number244_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host244 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host244 = -629821591520741733731871451506739200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost244
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host244 = -263086910517829392555052827202560 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host244).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
