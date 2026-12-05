import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost395Pairs
import Erdos23Certificate90H8CoreHost395Grams
import Erdos23Certificate90H8WideWindow390
import Erdos23Certificate90H8CoreHost396Pairs
import Erdos23Certificate90H8CoreHost396Grams
import Erdos23Certificate90H8CoreHost397Pairs
import Erdos23Certificate90H8CoreHost397Grams
import Erdos23Certificate90H8CoreHost398Pairs
import Erdos23Certificate90H8CoreHost398Grams
import Erdos23Certificate90H8CoreHost399Pairs
import Erdos23Certificate90H8CoreHost399Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked395 : score (matrix 8 0x12365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host395 = matrix 8 0x12365b3 :=
    Erdos23Certificate90H8.padded_eq 0x12365b3 Erdos23Certificate90H8Core.padding395 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host395 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host395 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags395_2, Erdos23Certificate90H8Core.tagOK395_2, Erdos23Certificate90H8Core.tagLabel395_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host395 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags395_3, Erdos23Certificate90H8Core.tagOK395_3, Erdos23Certificate90H8Core.tagLabel395_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host395 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags395_4, Erdos23Certificate90H8Core.tagOK395_4, Erdos23Certificate90H8Core.tagLabel395_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host395 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags395_5, Erdos23Certificate90H8Core.tagOK395_5, Erdos23Certificate90H8Core.tagLabel395_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host395 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags395_6, Erdos23Certificate90H8Core.tagOK395_6, Erdos23Certificate90H8Core.tagLabel395_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host395 = -1709131935624277638684672000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host395 tags4 tags5).trans Erdos23Certificate90H8Core.number395_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host395 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_5 Erdos23Certificate90H8Core.tagOK395_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host395 tags5).trans (hs.trans Erdos23Certificate90H8Core.number395_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host395 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host395 tags6).trans Erdos23Certificate90H8Core.number395_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host395 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host395 tags6).trans Erdos23Certificate90H8Core.number395_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host395 = 39591996628304714711040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host395 tags6).trans Erdos23Certificate90H8Core.number395_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host395 = -803616577251280396369920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host395 tags6).trans Erdos23Certificate90H8Core.number395_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host395 = 1596305610556548557783040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host395 tags6).trans Erdos23Certificate90H8Core.number395_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host395 = 3024224806575244342837636743616512000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host395 tags6).trans Erdos23Certificate90H8Core.number395_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host395 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host395 tags6).trans Erdos23Certificate90H8Core.number395_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host395 = 2010929086463583118429770951868231680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host395 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host395 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host395 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host395 = -200782662503500367394619296595968000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host395 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host395 = -585757016209393741353763111668940800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host395 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host395 = -31866091450880495997136962061762560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host395 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host395 = -331288091788450343502445472115302400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host395 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host395 = 828476195241538364050428260315627520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host395 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host395 = -1090911735611280485296271795405537280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host395 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host395 = -1827709288741099012118540265154560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host395 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host395 = 215521423697983647816345049649049600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host395 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host395 = -286424744090771892156424361194291200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host395 Erdos23Certificate90H8Core.tags395_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host395 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number395_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host395 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host395 = -2673705012081607910190023873096601600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost395
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host395 = -262456736981624329134406954137600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host395).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked396 : score (matrix 8 0x40365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host396 = matrix 8 0x40365b3 :=
    Erdos23Certificate90H8.padded_eq 0x40365b3 Erdos23Certificate90H8Core.padding396 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host396 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host396 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags396_2, Erdos23Certificate90H8Core.tagOK396_2, Erdos23Certificate90H8Core.tagLabel396_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host396 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags396_3, Erdos23Certificate90H8Core.tagOK396_3, Erdos23Certificate90H8Core.tagLabel396_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host396 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags396_4, Erdos23Certificate90H8Core.tagOK396_4, Erdos23Certificate90H8Core.tagLabel396_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host396 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags396_5, Erdos23Certificate90H8Core.tagOK396_5, Erdos23Certificate90H8Core.tagLabel396_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host396 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags396_6, Erdos23Certificate90H8Core.tagOK396_6, Erdos23Certificate90H8Core.tagLabel396_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host396 = -3772801399412167854842880000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host396 tags4 tags5).trans Erdos23Certificate90H8Core.number396_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host396 = 12949770488767580160000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_5 Erdos23Certificate90H8Core.tagOK396_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host396 tags5).trans (hs.trans Erdos23Certificate90H8Core.number396_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host396 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host396 tags6).trans Erdos23Certificate90H8Core.number396_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host396 = -267932573339843833344000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host396 tags6).trans Erdos23Certificate90H8Core.number396_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host396 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host396 tags6).trans Erdos23Certificate90H8Core.number396_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host396 = 3218164135572926263492137481846272000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host396 tags6).trans Erdos23Certificate90H8Core.number396_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host396 = 285737547963114752440320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host396 tags6).trans Erdos23Certificate90H8Core.number396_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host396 = -834574320358370646324279898065408000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host396 tags6).trans Erdos23Certificate90H8Core.number396_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host396 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host396 tags6).trans Erdos23Certificate90H8Core.number396_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host396 = 1154759831236688921309352469932288000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host396 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host396 = 668870661897928897041375590324428800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host396 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host396 = 30198753770225509212509284201267200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host396 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host396 = 1374226966498732601248715031423590400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host396 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host396 = -616075660193000483056200191301058560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host396 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host396 = -336593751992791039269640970047641600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host396 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host396 = 130396021516384648544653969722163200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host396 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host396 = 1713785485663889501241201859412213760 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host396 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host396 = 114399430500954299919944660804136960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host396 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host396 = -465882742452965537378651791940352000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host396 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host396 = -24356283562234758660176429678592000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host396 Erdos23Certificate90H8Core.tags396_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host396 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number396_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host396 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host396 = -2975516598567282867559902755420582400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost396
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host396 = -590244724769044045825521688787274240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host396).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked397 : score (matrix 8 0x44365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host397 = matrix 8 0x44365b3 :=
    Erdos23Certificate90H8.padded_eq 0x44365b3 Erdos23Certificate90H8Core.padding397 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host397 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host397 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags397_2, Erdos23Certificate90H8Core.tagOK397_2, Erdos23Certificate90H8Core.tagLabel397_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host397 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags397_3, Erdos23Certificate90H8Core.tagOK397_3, Erdos23Certificate90H8Core.tagLabel397_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host397 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags397_4, Erdos23Certificate90H8Core.tagOK397_4, Erdos23Certificate90H8Core.tagLabel397_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host397 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags397_5, Erdos23Certificate90H8Core.tagOK397_5, Erdos23Certificate90H8Core.tagLabel397_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host397 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags397_6, Erdos23Certificate90H8Core.tagOK397_6, Erdos23Certificate90H8Core.tagLabel397_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host397 = -3844709989689936407040000000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host397 tags4 tags5).trans Erdos23Certificate90H8Core.number397_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host397 = 4316590162922526720000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_5 Erdos23Certificate90H8Core.tagOK397_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host397 tags5).trans (hs.trans Erdos23Certificate90H8Core.number397_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host397 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host397 tags6).trans Erdos23Certificate90H8Core.number397_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host397 = -35750888466685490165760000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host397 tags6).trans Erdos23Certificate90H8Core.number397_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host397 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host397 tags6).trans Erdos23Certificate90H8Core.number397_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host397 = 6235963429833858028492800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host397 tags6).trans Erdos23Certificate90H8Core.number397_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host397 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host397 tags6).trans Erdos23Certificate90H8Core.number397_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host397 = -1326620140907181557806582088730624000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host397 tags6).trans Erdos23Certificate90H8Core.number397_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host397 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host397 tags6).trans Erdos23Certificate90H8Core.number397_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host397 = -462481795562899082751368741274992640 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host397 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host397 = 30959929940003429551584295326105600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host397 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host397 = -8478841987289206763599254346137600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host397 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host397 = -580930609973705204958680688463011840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host397 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host397 = 423712900281233209163433271868620800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host397 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host397 = -84087422632533793923125084344320000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host397 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host397 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host397 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host397 = 84674218087212734646631735504035840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host397 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host397 = 232240985318832164742936189609953280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host397 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host397 = 24340727837589091936518996901785600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host397 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host397 = 3201558903219461874154770294374400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host397 Erdos23Certificate90H8Core.tags397_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host397 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number397_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host397 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host397 = -696613125427134692807642809281638400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost397
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host397 = -262474282494789088699406935848960 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host397).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked398 : score (matrix 8 0x80365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host398 = matrix 8 0x80365b3 :=
    Erdos23Certificate90H8.padded_eq 0x80365b3 Erdos23Certificate90H8Core.padding398 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host398 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host398 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags398_2, Erdos23Certificate90H8Core.tagOK398_2, Erdos23Certificate90H8Core.tagLabel398_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host398 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags398_3, Erdos23Certificate90H8Core.tagOK398_3, Erdos23Certificate90H8Core.tagLabel398_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host398 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags398_4, Erdos23Certificate90H8Core.tagOK398_4, Erdos23Certificate90H8Core.tagLabel398_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host398 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags398_5, Erdos23Certificate90H8Core.tagOK398_5, Erdos23Certificate90H8Core.tagLabel398_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host398 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags398_6, Erdos23Certificate90H8Core.tagOK398_6, Erdos23Certificate90H8Core.tagLabel398_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host398 = -2905300395963488277393408000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host398 tags4 tags5).trans Erdos23Certificate90H8Core.number398_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host398 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_5 Erdos23Certificate90H8Core.tagOK398_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host398 tags5).trans (hs.trans Erdos23Certificate90H8Core.number398_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host398 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host398 tags6).trans Erdos23Certificate90H8Core.number398_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host398 = 448222076305935183808955243615232000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host398 tags6).trans Erdos23Certificate90H8Core.number398_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host398 = -61132987081118235064320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host398 tags6).trans Erdos23Certificate90H8Core.number398_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host398 = -2003334718581791115414808139850240000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host398 tags6).trans Erdos23Certificate90H8Core.number398_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host398 = 4988065124593956062085120000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host398 tags6).trans Erdos23Certificate90H8Core.number398_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host398 = -2586646982877265805875098979281408000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host398 tags6).trans Erdos23Certificate90H8Core.number398_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host398 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host398 tags6).trans Erdos23Certificate90H8Core.number398_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host398 = 1237016072128745378239700126030714880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host398 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host398 = 2466143391824134206621068947910031360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host398 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host398 = 67735238055995264495969469136896000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host398 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host398 = 2119373560593194569836424365390520320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host398 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host398 = 41474584272575167550352181212180480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host398 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host398 = 188071945877939011707640687029964800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host398 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host398 = 576260839062953184808996202765721600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host398 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host398 = 1255630094095436696323211935796305920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host398 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host398 = 27598741234398653684057778050380800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host398 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host398 = -233973382882088801114014382763724800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host398 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host398 = -321807544646740188735164817486643200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host398 Erdos23Certificate90H8Core.tags398_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host398 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number398_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host398 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host398 = -5303658560580006691086317478160454400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost398
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host398 = -262904567235735521634860604522240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host398).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked399 : score (matrix 8 0x82365b3) < 0 := by
  have padded : Erdos23Certificate90H8Core.host399 = matrix 8 0x82365b3 :=
    Erdos23Certificate90H8.padded_eq 0x82365b3 Erdos23Certificate90H8Core.padding399 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host399 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host399 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags399_2, Erdos23Certificate90H8Core.tagOK399_2, Erdos23Certificate90H8Core.tagLabel399_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host399 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags399_3, Erdos23Certificate90H8Core.tagOK399_3, Erdos23Certificate90H8Core.tagLabel399_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host399 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags399_4, Erdos23Certificate90H8Core.tagOK399_4, Erdos23Certificate90H8Core.tagLabel399_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host399 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags399_5, Erdos23Certificate90H8Core.tagOK399_5, Erdos23Certificate90H8Core.tagLabel399_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host399 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags399_6, Erdos23Certificate90H8Core.tagOK399_6, Erdos23Certificate90H8Core.tagLabel399_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host399 = -3948419750932415364350976000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host399 tags4 tags5).trans Erdos23Certificate90H8Core.number399_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host399 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_5 Erdos23Certificate90H8Core.tagOK399_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host399 tags5).trans (hs.trans Erdos23Certificate90H8Core.number399_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host399 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host399 tags6).trans Erdos23Certificate90H8Core.number399_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host399 = 0 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host399 tags6).trans Erdos23Certificate90H8Core.number399_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host399 = 0 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host399 tags6).trans Erdos23Certificate90H8Core.number399_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host399 = -513349124430983386463044231813632000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host399 tags6).trans Erdos23Certificate90H8Core.number399_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host399 = 3517024584233855900620800000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host399 tags6).trans Erdos23Certificate90H8Core.number399_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host399 = 5254563363152055149524875361938432000 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host399 tags6).trans Erdos23Certificate90H8Core.number399_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host399 = 0 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host399 tags6).trans Erdos23Certificate90H8Core.number399_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host399 = -759515670295596809808862851630489600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host399 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host399 = -79672858862784398814578141628887040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host399 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host399 = -82849867282775925474094467602841600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host399 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host399 = 823758453206182143508291803396956160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host399 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host399 = 14142255858183887416022545986539520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host399 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host399 = 62603376983398576566746701523712000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host399 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host399 = 579133572640439485395810630621634560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host399 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host399 = -29612984383291764328747124276551680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host399 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host399 = -26480813779978328631585501313152000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host399 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host399 = 226551815425362248026427955911270400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host399 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host399 = -113546353947632555869936312831180800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host399 Erdos23Certificate90H8Core.tags399_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host399 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number399_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host399 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host399 = -4924592272886455586701174973335545600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost399
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host399 = -262275302436729384024605053735680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host399).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
