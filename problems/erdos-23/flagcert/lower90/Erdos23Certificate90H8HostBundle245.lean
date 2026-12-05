import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost245Pairs
import Erdos23Certificate90H8CoreHost245Grams
import Erdos23Certificate90H8WideWindow240
import Erdos23Certificate90H8CoreHost246Pairs
import Erdos23Certificate90H8CoreHost246Grams
import Erdos23Certificate90H8CoreHost247Pairs
import Erdos23Certificate90H8CoreHost247Grams
import Erdos23Certificate90H8CoreHost248Pairs
import Erdos23Certificate90H8CoreHost248Grams
import Erdos23Certificate90H8CoreHost249Pairs
import Erdos23Certificate90H8CoreHost249Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked245 : score (matrix 8 0x4080873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host245 = matrix 8 0x4080873 :=
    Erdos23Certificate90H8.padded_eq 0x4080873 Erdos23Certificate90H8Core.padding245 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host245 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host245 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags245_2, Erdos23Certificate90H8Core.tagOK245_2, Erdos23Certificate90H8Core.tagLabel245_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host245 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags245_3, Erdos23Certificate90H8Core.tagOK245_3, Erdos23Certificate90H8Core.tagLabel245_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host245 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags245_4, Erdos23Certificate90H8Core.tagOK245_4, Erdos23Certificate90H8Core.tagLabel245_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host245 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags245_5, Erdos23Certificate90H8Core.tagOK245_5, Erdos23Certificate90H8Core.tagLabel245_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host245 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags245_6, Erdos23Certificate90H8Core.tagOK245_6, Erdos23Certificate90H8Core.tagLabel245_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host245 = -202672491617846700527616000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host245 tags4 tags5).trans Erdos23Certificate90H8Core.number245_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host245 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_5 Erdos23Certificate90H8Core.tagOK245_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host245 tags5).trans (hs.trans Erdos23Certificate90H8Core.number245_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host245 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host245 tags6).trans Erdos23Certificate90H8Core.number245_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host245 = -367061334661341435709440000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host245 tags6).trans Erdos23Certificate90H8Core.number245_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host245 = -843850607540229935097752979689472000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host245 tags6).trans Erdos23Certificate90H8Core.number245_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host245 = 1297469050725747552012530098790400000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host245 tags6).trans Erdos23Certificate90H8Core.number245_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host245 = 1399017261171116580618240000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host245 tags6).trans Erdos23Certificate90H8Core.number245_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host245 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host245 tags6).trans Erdos23Certificate90H8Core.number245_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host245 = -55622041039971518272091879270400000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host245 tags6).trans Erdos23Certificate90H8Core.number245_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host245 = -121123519978626701841124217055651840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host245 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host245 = 443949652004581582934402394468864000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host245 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host245 = -14158518157837318058275924721664000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host245 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host245 = 431859143680936674438775604782694400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host245 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host245 = -105503469451552755387703680151265280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host245 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host245 = -87117089472792155772116915873587200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host245 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host245 = -558462383470295955809864043564441600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host245 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host245 = -839222283944150489641995442187919360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host245 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host245 = -53413005014865349461391694958136320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host245 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host245 = 92101562248464785996371825774387200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host245 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host245 = -274003504668303027596358195452313600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host245 Erdos23Certificate90H8Core.tags245_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host245 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number245_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host245 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host245 = -142449555532175067938331148153344000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost245
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host245 = -263134719141235113742197261849600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host245).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked246 : score (matrix 8 0x8080873) < 0 := by
  have padded : Erdos23Certificate90H8Core.host246 = matrix 8 0x8080873 :=
    Erdos23Certificate90H8.padded_eq 0x8080873 Erdos23Certificate90H8Core.padding246 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host246 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host246 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags246_2, Erdos23Certificate90H8Core.tagOK246_2, Erdos23Certificate90H8Core.tagLabel246_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host246 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags246_3, Erdos23Certificate90H8Core.tagOK246_3, Erdos23Certificate90H8Core.tagLabel246_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host246 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags246_4, Erdos23Certificate90H8Core.tagOK246_4, Erdos23Certificate90H8Core.tagLabel246_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host246 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags246_5, Erdos23Certificate90H8Core.tagOK246_5, Erdos23Certificate90H8Core.tagLabel246_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host246 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags246_6, Erdos23Certificate90H8Core.tagOK246_6, Erdos23Certificate90H8Core.tagLabel246_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host246 = 84790450776412608353280000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host246 tags4 tags5).trans Erdos23Certificate90H8Core.number246_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host246 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_5 Erdos23Certificate90H8Core.tagOK246_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host246 tags5).trans (hs.trans Erdos23Certificate90H8Core.number246_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host246 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host246 tags6).trans Erdos23Certificate90H8Core.number246_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host246 = 876225129258916096992829883409408000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host246 tags6).trans Erdos23Certificate90H8Core.number246_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host246 = -255690705432470459359802096498688000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host246 tags6).trans Erdos23Certificate90H8Core.number246_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host246 = -255003187775162785136640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host246 tags6).trans Erdos23Certificate90H8Core.number246_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host246 = -1062553880313062928157644640484352000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host246 tags6).trans Erdos23Certificate90H8Core.number246_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host246 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host246 tags6).trans Erdos23Certificate90H8Core.number246_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host246 = -55386428137022190717965066333184000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host246 tags6).trans Erdos23Certificate90H8Core.number246_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host246 = -55710515478362013961515067021747200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host246 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host246 = 391436706746701530557185602871848960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host246 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host246 = -11767580965059213744600117682176000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host246 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host246 = 314270670878210686476491777396736000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host246 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host246 = 175963408914556961367750025911060480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host246 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host246 = 10248334231417010543783663025408000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host246 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host246 = 462356278870744945671781429167575040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host246 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host246 = -170188196043988057637803071553228800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host246 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host246 = -40706455748466216038416716865804800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host246 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host246 = 34819073852777679404157929841715200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host246 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host246 = 6592619405274327629181834471014400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host246 Erdos23Certificate90H8Core.tags246_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host246 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number246_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host246 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host246 = -449958596143159119958952630882169600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost246
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host246 = -262873101741137716897261226584320 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host246).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked247 : score (matrix 8 0x2073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host247 = matrix 8 0x2073 :=
    Erdos23Certificate90H8.padded_eq 0x2073 Erdos23Certificate90H8Core.padding247 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host247 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host247 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags247_2, Erdos23Certificate90H8Core.tagOK247_2, Erdos23Certificate90H8Core.tagLabel247_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host247 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags247_3, Erdos23Certificate90H8Core.tagOK247_3, Erdos23Certificate90H8Core.tagLabel247_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host247 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags247_4, Erdos23Certificate90H8Core.tagOK247_4, Erdos23Certificate90H8Core.tagLabel247_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host247 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags247_5, Erdos23Certificate90H8Core.tagOK247_5, Erdos23Certificate90H8Core.tagLabel247_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host247 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags247_6, Erdos23Certificate90H8Core.tagOK247_6, Erdos23Certificate90H8Core.tagLabel247_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host247 = 493764486841079959228416000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host247 tags4 tags5).trans Erdos23Certificate90H8Core.number247_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host247 = -51799081955070320640000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_5 Erdos23Certificate90H8Core.tagOK247_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host247 tags5).trans (hs.trans Erdos23Certificate90H8Core.number247_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host247 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host247 tags6).trans Erdos23Certificate90H8Core.number247_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host247 = -607011041117762648801280000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host247 tags6).trans Erdos23Certificate90H8Core.number247_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host247 = 1240437746087618619340800000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host247 tags6).trans Erdos23Certificate90H8Core.number247_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host247 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host247 tags6).trans Erdos23Certificate90H8Core.number247_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host247 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host247 tags6).trans Erdos23Certificate90H8Core.number247_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host247 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host247 tags6).trans Erdos23Certificate90H8Core.number247_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host247 = -877975797254026673664000000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host247 tags6).trans Erdos23Certificate90H8Core.number247_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host247 = -611433023812211736891763005401948160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host247 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host247 = 629168010962701196495949644583751680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host247 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host247 = 41171981680497601499956344609177600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host247 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host247 = 363764927719608039359260891862999040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host247 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host247 = -274772039648573359197395506429009920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host247 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host247 = 106240760864691899701697124492902400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host247 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host247 = -567957749568427498768188420562698240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host247 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host247 = 1029743313119000493093247851704401920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host247 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host247 = 189250583565686594266377722918522880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host247 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host247 = 366170131895986495394077122748108800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host247 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host247 = 747613265552843047531817461029273600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host247 Erdos23Certificate90H8Core.tags247_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host247 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number247_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host247 = -2938357669058453047633920000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host247 = 721717765549235329163157417686860800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost247
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host247 = -263428575576010521789350757657600 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host247).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked248 : score (matrix 8 0x82073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host248 = matrix 8 0x82073 :=
    Erdos23Certificate90H8.padded_eq 0x82073 Erdos23Certificate90H8Core.padding248 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host248 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host248 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags248_2, Erdos23Certificate90H8Core.tagOK248_2, Erdos23Certificate90H8Core.tagLabel248_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host248 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags248_3, Erdos23Certificate90H8Core.tagOK248_3, Erdos23Certificate90H8Core.tagLabel248_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host248 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags248_4, Erdos23Certificate90H8Core.tagOK248_4, Erdos23Certificate90H8Core.tagLabel248_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host248 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags248_5, Erdos23Certificate90H8Core.tagOK248_5, Erdos23Certificate90H8Core.tagLabel248_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host248 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags248_6, Erdos23Certificate90H8Core.tagOK248_6, Erdos23Certificate90H8Core.tagLabel248_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host248 = 1336684129637587172563968000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host248 tags4 tags5).trans Erdos23Certificate90H8Core.number248_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host248 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_5 Erdos23Certificate90H8Core.tagOK248_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host248 tags5).trans (hs.trans Erdos23Certificate90H8Core.number248_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host248 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host248 tags6).trans Erdos23Certificate90H8Core.number248_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host248 = -1217548078312512148491775497403392000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host248 tags6).trans Erdos23Certificate90H8Core.number248_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host248 = 686936244251104772072926852343808000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host248 tags6).trans Erdos23Certificate90H8Core.number248_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host248 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host248 tags6).trans Erdos23Certificate90H8Core.number248_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host248 = 174457159747064753771520000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host248 tags6).trans Erdos23Certificate90H8Core.number248_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host248 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host248 tags6).trans Erdos23Certificate90H8Core.number248_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host248 = -168905261435075408517120000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host248 tags6).trans Erdos23Certificate90H8Core.number248_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host248 = -117675552799288336553564745502494720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host248 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host248 = 150402868725214963084336848810086400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host248 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host248 = 15605015032035614230431789234585600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host248 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host248 = -340454608594127116245885591559065600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host248 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host248 = 8566670566318316490848272872837120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host248 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host248 = 50828931951330504612251052749260800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host248 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host248 = 605669564232463074122498026076098560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host248 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host248 = 722561078315307693744476362735902720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host248 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host248 = -49385295123886426097695166273418240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host248 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host248 = 63588364054061891192665831267430400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host248 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host248 = 148291291307548576691880889024512000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host248 Erdos23Certificate90H8Core.tags248_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host248 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number248_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host248 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host248 = -632099447043828853240007010651974400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost248
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host248 = -263185882798519950004086275823360 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host248).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked249 : score (matrix 8 0x2082073) < 0 := by
  have padded : Erdos23Certificate90H8Core.host249 = matrix 8 0x2082073 :=
    Erdos23Certificate90H8.padded_eq 0x2082073 Erdos23Certificate90H8Core.padding249 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host249 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host249 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags249_2, Erdos23Certificate90H8Core.tagOK249_2, Erdos23Certificate90H8Core.tagLabel249_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host249 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags249_3, Erdos23Certificate90H8Core.tagOK249_3, Erdos23Certificate90H8Core.tagLabel249_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host249 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags249_4, Erdos23Certificate90H8Core.tagOK249_4, Erdos23Certificate90H8Core.tagLabel249_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host249 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags249_5, Erdos23Certificate90H8Core.tagOK249_5, Erdos23Certificate90H8Core.tagLabel249_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host249 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags249_6, Erdos23Certificate90H8Core.tagOK249_6, Erdos23Certificate90H8Core.tagLabel249_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host249 = 1325405609345819179487232000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host249 tags4 tags5).trans Erdos23Certificate90H8Core.number249_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host249 = -25899540977535160320000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_5 Erdos23Certificate90H8Core.tagOK249_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host249 tags5).trans (hs.trans Erdos23Certificate90H8Core.number249_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host249 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host249 tags6).trans Erdos23Certificate90H8Core.number249_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host249 = -34301378502267958747438770235392000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host249 tags6).trans Erdos23Certificate90H8Core.number249_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host249 = -1233991805597383890369733274810880000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host249 tags6).trans Erdos23Certificate90H8Core.number249_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host249 = 959813632271513114726400000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host249 tags6).trans Erdos23Certificate90H8Core.number249_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host249 = 178217601140880116766720000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host249 tags6).trans Erdos23Certificate90H8Core.number249_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host249 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host249 tags6).trans Erdos23Certificate90H8Core.number249_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host249 = -758180264866824570946560000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host249 tags6).trans Erdos23Certificate90H8Core.number249_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host249 = 445298922984998287697332440637255680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host249 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host249 = 625253969786158344782078529838110720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host249 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host249 = 78299009788055578744872001418035200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host249 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host249 = 163112073940705126930920909442252800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host249 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host249 = 135859694568076429114571042762649600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host249 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host249 = 65280668452477583235911307607449600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host249 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host249 = 416119409756614155630431052984360960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host249 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host249 = 674790552501853315673129510375055360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host249 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host249 = 108415307094517573338379778229350400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host249 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host249 = -215586952697318711000341422101760000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host249 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host249 = -464721911942328664726551416458444800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host249 Erdos23Certificate90H8Core.tags249_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host249 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number249_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host249 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host249 = -2443447598264061834995531349984000000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost249
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host249 = -263001216051984978177660295956480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host249).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
