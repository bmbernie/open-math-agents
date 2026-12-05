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
import Erdos23Certificate90H8CoreHost215Pairs
import Erdos23Certificate90H8CoreHost215Grams
import Erdos23Certificate90H8WideWindow210
import Erdos23Certificate90H8CoreHost216Pairs
import Erdos23Certificate90H8CoreHost216Grams
import Erdos23Certificate90H8CoreHost217Pairs
import Erdos23Certificate90H8CoreHost217Grams
import Erdos23Certificate90H8CoreHost218Pairs
import Erdos23Certificate90H8CoreHost218Grams
import Erdos23Certificate90H8CoreHost219Pairs
import Erdos23Certificate90H8CoreHost219Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked215 : score (matrix 8 0x1008473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host215 = matrix 8 0x1008473 :=
    Erdos23Certificate90H8.padded_eq 0x1008473 Erdos23Certificate90H8Core.padding215 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host215 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host215 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags215_2, Erdos23Certificate90H8Core.tagOK215_2, Erdos23Certificate90H8Core.tagLabel215_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host215 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags215_3, Erdos23Certificate90H8Core.tagOK215_3, Erdos23Certificate90H8Core.tagLabel215_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host215 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags215_4, Erdos23Certificate90H8Core.tagOK215_4, Erdos23Certificate90H8Core.tagLabel215_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host215 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags215_5, Erdos23Certificate90H8Core.tagOK215_5, Erdos23Certificate90H8Core.tagLabel215_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host215 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags215_6, Erdos23Certificate90H8Core.tagOK215_6, Erdos23Certificate90H8Core.tagLabel215_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host215 = 1369417137468011471702016000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host215 tags4 tags5).trans Erdos23Certificate90H8Core.number215_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host215 = -302161311404576870400000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host215 Erdos23Certificate90H8Core.tags215_5 Erdos23Certificate90H8Core.tagOK215_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host215 tags5).trans (hs.trans Erdos23Certificate90H8Core.number215_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host215 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host215 tags6).trans Erdos23Certificate90H8Core.number215_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host215 = 360118331339826496236891862966272000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host215 tags6).trans Erdos23Certificate90H8Core.number215_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host215 = -186703447031523258439680000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host215 tags6).trans Erdos23Certificate90H8Core.number215_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host215 = -1092122433780408387624960000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host215 tags6).trans Erdos23Certificate90H8Core.number215_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host215 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host215 tags6).trans Erdos23Certificate90H8Core.number215_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host215 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host215 tags6).trans Erdos23Certificate90H8Core.number215_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host215 = 70007423756750811555840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host215 tags6).trans Erdos23Certificate90H8Core.number215_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host215 = 114598080361736643436816108603392000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host215 Erdos23Certificate90H8Core.tags215_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host215 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host215 = 4465660972290704038726339402436290560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host215 Erdos23Certificate90H8Core.tags215_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host215 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host215 = -85637538580246271470315711070208000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host215 symm Erdos23Certificate90H8Core.tags215_2 Erdos23Certificate90H8Core.tagOK215_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host215 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host215 = -3415398068160613666797458162019471360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host215 Erdos23Certificate90H8Core.tags215_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host215 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host215 = -39024430708287669920473811682263040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host215 Erdos23Certificate90H8Core.tags215_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host215 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host215 = 10670724335214204538859882231500800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host215 symm Erdos23Certificate90H8Core.tags215_3 Erdos23Certificate90H8Core.tagOK215_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host215 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host215 = -2467572596827394584316252821733376000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host215 Erdos23Certificate90H8Core.tags215_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host215 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host215 = 448386044214768923966381965950935040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host215 Erdos23Certificate90H8Core.tags215_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host215 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host215 = 194219359422938816306986851192852480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host215 Erdos23Certificate90H8Core.tags215_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host215 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host215 = 64578689093247817311205152928819200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host215 symm Erdos23Certificate90H8Core.tags215_3 Erdos23Certificate90H8Core.tagOK215_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host215 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host215 = 749775547772978026158553689450086400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host215 symm Erdos23Certificate90H8Core.tags215_3 Erdos23Certificate90H8Core.tagOK215_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host215 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number215_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host215 = -3001071720844148402626560000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host215 = 2741996106025075541249398370294668800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost215
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host215 = -263131255946320406411220450501120 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host215).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked216 : score (matrix 8 0x2008473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host216 = matrix 8 0x2008473 :=
    Erdos23Certificate90H8.padded_eq 0x2008473 Erdos23Certificate90H8Core.padding216 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host216 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host216 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags216_2, Erdos23Certificate90H8Core.tagOK216_2, Erdos23Certificate90H8Core.tagLabel216_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host216 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags216_3, Erdos23Certificate90H8Core.tagOK216_3, Erdos23Certificate90H8Core.tagLabel216_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host216 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags216_4, Erdos23Certificate90H8Core.tagOK216_4, Erdos23Certificate90H8Core.tagLabel216_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host216 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags216_5, Erdos23Certificate90H8Core.tagOK216_5, Erdos23Certificate90H8Core.tagLabel216_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host216 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags216_6, Erdos23Certificate90H8Core.tagOK216_6, Erdos23Certificate90H8Core.tagLabel216_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host216 = 1691650252786656071669760000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host216 tags4 tags5).trans Erdos23Certificate90H8Core.number216_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host216 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host216 Erdos23Certificate90H8Core.tags216_5 Erdos23Certificate90H8Core.tagOK216_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host216 tags5).trans (hs.trans Erdos23Certificate90H8Core.number216_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host216 = -1384701936492127592908800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host216 tags6).trans Erdos23Certificate90H8Core.number216_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host216 = -1442710730164092206146560000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host216 tags6).trans Erdos23Certificate90H8Core.number216_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host216 = -170053623115223837552640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host216 tags6).trans Erdos23Certificate90H8Core.number216_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host216 = -83120719259074881162240000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host216 tags6).trans Erdos23Certificate90H8Core.number216_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host216 = -174007484155578389944320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host216 tags6).trans Erdos23Certificate90H8Core.number216_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host216 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host216 tags6).trans Erdos23Certificate90H8Core.number216_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host216 = -510520021918626651402240000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host216 tags6).trans Erdos23Certificate90H8Core.number216_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host216 = -37219193979266556645844061722152960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host216 Erdos23Certificate90H8Core.tags216_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host216 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host216 = 176829706975975301484916937449758720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host216 Erdos23Certificate90H8Core.tags216_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host216 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host216 = -120258031329806552295362168345395200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host216 symm Erdos23Certificate90H8Core.tags216_2 Erdos23Certificate90H8Core.tagOK216_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host216 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host216 = 603926898054401589562162924195921920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host216 Erdos23Certificate90H8Core.tags216_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host216 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host216 = 292693003693061698945731636774604800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host216 Erdos23Certificate90H8Core.tags216_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host216 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host216 = -149216891541325951807067301495705600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host216 symm Erdos23Certificate90H8Core.tags216_3 Erdos23Certificate90H8Core.tagOK216_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host216 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host216 = 1022158384548013011301582196797931520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host216 Erdos23Certificate90H8Core.tags216_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host216 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host216 = -368867421014065059675807517008568320 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host216 Erdos23Certificate90H8Core.tags216_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host216 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host216 = -163776200662876792980115887109493760 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host216 Erdos23Certificate90H8Core.tags216_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host216 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host216 = -33745524054817974199254920561356800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host216 symm Erdos23Certificate90H8Core.tags216_3 Erdos23Certificate90H8Core.tagOK216_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host216 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host216 = -118741868211787690389878481990451200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host216 symm Erdos23Certificate90H8Core.tags216_3 Erdos23Certificate90H8Core.tagOK216_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host216 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number216_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host216 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host216 = 947835574264897130523929493631910400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost216
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host216 = -262874761052700022047149382996480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host216).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked217 : score (matrix 8 0x10473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host217 = matrix 8 0x10473 :=
    Erdos23Certificate90H8.padded_eq 0x10473 Erdos23Certificate90H8Core.padding217 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host217 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host217 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags217_2, Erdos23Certificate90H8Core.tagOK217_2, Erdos23Certificate90H8Core.tagLabel217_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host217 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags217_3, Erdos23Certificate90H8Core.tagOK217_3, Erdos23Certificate90H8Core.tagLabel217_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host217 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags217_4, Erdos23Certificate90H8Core.tagOK217_4, Erdos23Certificate90H8Core.tagLabel217_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host217 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags217_5, Erdos23Certificate90H8Core.tagOK217_5, Erdos23Certificate90H8Core.tagLabel217_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host217 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags217_6, Erdos23Certificate90H8Core.tagOK217_6, Erdos23Certificate90H8Core.tagLabel217_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host217 = 414819199455250555671552000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host217 tags4 tags5).trans Erdos23Certificate90H8Core.number217_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host217 = -125181114724753274880000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host217 Erdos23Certificate90H8Core.tags217_5 Erdos23Certificate90H8Core.tagOK217_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host217 tags5).trans (hs.trans Erdos23Certificate90H8Core.number217_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host217 = 6591637010179946296535040000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host217 tags6).trans Erdos23Certificate90H8Core.number217_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host217 = -792954387147206411043840000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host217 tags6).trans Erdos23Certificate90H8Core.number217_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host217 = -583164968039504651243520000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host217 tags6).trans Erdos23Certificate90H8Core.number217_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host217 = -759014590386500493534720000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host217 tags6).trans Erdos23Certificate90H8Core.number217_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host217 = -183947901347585757634560000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host217 tags6).trans Erdos23Certificate90H8Core.number217_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host217 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host217 tags6).trans Erdos23Certificate90H8Core.number217_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host217 = -859817334467163368862720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host217 tags6).trans Erdos23Certificate90H8Core.number217_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host217 = 130192849186516984397012186869186560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host217 Erdos23Certificate90H8Core.tags217_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host217 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host217 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host217 Erdos23Certificate90H8Core.tags217_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host217 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host217 = 12787546059393021784561694411980800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host217 symm Erdos23Certificate90H8Core.tags217_2 Erdos23Certificate90H8Core.tagOK217_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host217 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host217 = 59590352336445581949222661089239040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host217 Erdos23Certificate90H8Core.tags217_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host217 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host217 = -138388318345074581192824267641169920 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host217 Erdos23Certificate90H8Core.tags217_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host217 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host217 = -34491481179084279535324116008908800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host217 symm Erdos23Certificate90H8Core.tags217_3 Erdos23Certificate90H8Core.tagOK217_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host217 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host217 = -928860563505960892467995192663777280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host217 Erdos23Certificate90H8Core.tags217_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host217 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host217 = -222574605540365095406948698276515840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host217 Erdos23Certificate90H8Core.tags217_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host217 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host217 = -19576963282769315977902873499054080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host217 Erdos23Certificate90H8Core.tags217_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host217 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host217 = -121857311995475281913376257964595200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host217 symm Erdos23Certificate90H8Core.tags217_3 Erdos23Certificate90H8Core.tagOK217_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host217 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host217 = -159408591398176918722382074426163200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host217 symm Erdos23Certificate90H8Core.tags217_3 Erdos23Certificate90H8Core.tagOK217_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host217 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number217_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host217 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host217 = -2280052025340116948673057288240364800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost217
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host217 = -263199482184830751782226350142720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host217).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked218 : score (matrix 8 0x410473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host218 = matrix 8 0x410473 :=
    Erdos23Certificate90H8.padded_eq 0x410473 Erdos23Certificate90H8Core.padding218 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host218 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host218 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags218_2, Erdos23Certificate90H8Core.tagOK218_2, Erdos23Certificate90H8Core.tagLabel218_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host218 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags218_3, Erdos23Certificate90H8Core.tagOK218_3, Erdos23Certificate90H8Core.tagLabel218_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host218 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags218_4, Erdos23Certificate90H8Core.tagOK218_4, Erdos23Certificate90H8Core.tagLabel218_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host218 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags218_5, Erdos23Certificate90H8Core.tagOK218_5, Erdos23Certificate90H8Core.tagLabel218_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host218 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags218_6, Erdos23Certificate90H8Core.tagOK218_6, Erdos23Certificate90H8Core.tagLabel218_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host218 = -15129352191777503404032000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host218 tags4 tags5).trans Erdos23Certificate90H8Core.number218_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host218 = -198563147494436229120000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host218 Erdos23Certificate90H8Core.tags218_5 Erdos23Certificate90H8Core.tagOK218_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host218 tags5).trans (hs.trans Erdos23Certificate90H8Core.number218_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host218 = 8160206217408659311349760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host218 tags6).trans Erdos23Certificate90H8Core.number218_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host218 = -1152151874834995133890560000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host218 tags6).trans Erdos23Certificate90H8Core.number218_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host218 = -25710706671079472824320000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host218 tags6).trans Erdos23Certificate90H8Core.number218_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host218 = -1739653533089723488849920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host218 tags6).trans Erdos23Certificate90H8Core.number218_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host218 = -363088874936908302336000000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host218 tags6).trans Erdos23Certificate90H8Core.number218_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host218 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host218 tags6).trans Erdos23Certificate90H8Core.number218_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host218 = -837708348335522934251520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host218 tags6).trans Erdos23Certificate90H8Core.number218_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host218 = 2929783309624499999547748486977331200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host218 Erdos23Certificate90H8Core.tags218_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host218 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host218 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host218 Erdos23Certificate90H8Core.tags218_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host218 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host218 = -54334253247435594712215276473548800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host218 symm Erdos23Certificate90H8Core.tags218_2 Erdos23Certificate90H8Core.tagOK218_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host218 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host218 = -60786325939447676780724030289182720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host218 Erdos23Certificate90H8Core.tags218_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host218 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host218 = -389844064733328355349396723141468160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host218 Erdos23Certificate90H8Core.tags218_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host218 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host218 = -106090923920987494575428767126732800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host218 symm Erdos23Certificate90H8Core.tags218_3 Erdos23Certificate90H8Core.tagOK218_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host218 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host218 = -1369461569568317700906234612070563840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host218 Erdos23Certificate90H8Core.tags218_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host218 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host218 = 1227267205349569626282440146150440960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host218 Erdos23Certificate90H8Core.tags218_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host218 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host218 = -65479980665998653329037278290083840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host218 Erdos23Certificate90H8Core.tags218_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host218 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host218 = -344783233059111852276431742536908800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host218 symm Erdos23Certificate90H8Core.tags218_3 Erdos23Certificate90H8Core.tagOK218_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host218 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host218 = -749613258649596113076458628749721600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host218 symm Erdos23Certificate90H8Core.tags218_3 Erdos23Certificate90H8Core.tagOK218_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host218 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number218_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host218 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host218 = -4845120623698603190747523305048985600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost218
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host218 = -263338654540759249853730599424000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host218).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked219 : score (matrix 8 0x810473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host219 = matrix 8 0x810473 :=
    Erdos23Certificate90H8.padded_eq 0x810473 Erdos23Certificate90H8Core.padding219 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host219 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host219 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags219_2, Erdos23Certificate90H8Core.tagOK219_2, Erdos23Certificate90H8Core.tagLabel219_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host219 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags219_3, Erdos23Certificate90H8Core.tagOK219_3, Erdos23Certificate90H8Core.tagLabel219_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host219 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags219_4, Erdos23Certificate90H8Core.tagOK219_4, Erdos23Certificate90H8Core.tagLabel219_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host219 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags219_5, Erdos23Certificate90H8Core.tagOK219_5, Erdos23Certificate90H8Core.tagLabel219_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host219 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags219_6, Erdos23Certificate90H8Core.tagOK219_6, Erdos23Certificate90H8Core.tagLabel219_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host219 = 508056811347774489292800000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host219 tags4 tags5).trans Erdos23Certificate90H8Core.number219_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host219 = -99281573747218114560000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host219 Erdos23Certificate90H8Core.tags219_5 Erdos23Certificate90H8Core.tagOK219_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host219 tags5).trans (hs.trans Erdos23Certificate90H8Core.number219_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host219 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host219 tags6).trans Erdos23Certificate90H8Core.number219_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host219 = -677882617174469362360320000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host219 tags6).trans Erdos23Certificate90H8Core.number219_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host219 = -1013490434704005750159360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host219 tags6).trans Erdos23Certificate90H8Core.number219_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host219 = 2260255870749716786580480000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host219 tags6).trans Erdos23Certificate90H8Core.number219_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host219 = -355325616660333301678080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host219 tags6).trans Erdos23Certificate90H8Core.number219_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host219 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host219 tags6).trans Erdos23Certificate90H8Core.number219_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host219 = 3151771940138041709153280000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host219 tags6).trans Erdos23Certificate90H8Core.number219_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host219 = -2622786225039680003343176316058091520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host219 Erdos23Certificate90H8Core.tags219_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host219 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host219 = -350266362012011715488382555507916800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host219 Erdos23Certificate90H8Core.tags219_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host219 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host219 = 66446605194083579775959923831603200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host219 symm Erdos23Certificate90H8Core.tags219_2 Erdos23Certificate90H8Core.tagOK219_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host219 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host219 = 763423423049766607340590511542886400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host219 Erdos23Certificate90H8Core.tags219_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host219 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host219 = -355911416213061355950960659593113600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host219 Erdos23Certificate90H8Core.tags219_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host219 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host219 = 90742064405145206257468198390579200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host219 symm Erdos23Certificate90H8Core.tags219_3 Erdos23Certificate90H8Core.tagOK219_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host219 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host219 = 836291837866512771514606612184432640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host219 Erdos23Certificate90H8Core.tags219_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host219 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host219 = 129134197968829830413409734935142400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host219 Erdos23Certificate90H8Core.tags219_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host219 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host219 = -178814176237384530864669190512076800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host219 Erdos23Certificate90H8Core.tags219_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host219 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host219 = -127721059585525974629487258059673600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host219 symm Erdos23Certificate90H8Core.tags219_3 Erdos23Certificate90H8Core.tagOK219_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host219 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host219 = -274308737853843596929289012143718400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host219 symm Erdos23Certificate90H8Core.tags219_3 Erdos23Certificate90H8Core.tagOK219_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host219 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number219_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host219 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host219 = -1750597578819484845704552271776140800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost219
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host219 = -263047327147571339682282766087680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host219).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
