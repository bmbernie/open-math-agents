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
import Erdos23Certificate90H8CoreHost225Pairs
import Erdos23Certificate90H8CoreHost225Grams
import Erdos23Certificate90H8WideWindow225
import Erdos23Certificate90H8CoreHost226Pairs
import Erdos23Certificate90H8CoreHost226Grams
import Erdos23Certificate90H8CoreHost227Pairs
import Erdos23Certificate90H8CoreHost227Grams
import Erdos23Certificate90H8CoreHost228Pairs
import Erdos23Certificate90H8CoreHost228Grams
import Erdos23Certificate90H8CoreHost229Pairs
import Erdos23Certificate90H8CoreHost229Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked225 : score (matrix 8 0x2040473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host225 = matrix 8 0x2040473 :=
    Erdos23Certificate90H8.padded_eq 0x2040473 Erdos23Certificate90H8Core.padding225 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host225 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host225 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags225_2, Erdos23Certificate90H8Core.tagOK225_2, Erdos23Certificate90H8Core.tagLabel225_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host225 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags225_3, Erdos23Certificate90H8Core.tagOK225_3, Erdos23Certificate90H8Core.tagLabel225_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host225 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags225_4, Erdos23Certificate90H8Core.tagOK225_4, Erdos23Certificate90H8Core.tagLabel225_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host225 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags225_5, Erdos23Certificate90H8Core.tagOK225_5, Erdos23Certificate90H8Core.tagLabel225_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host225 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags225_6, Erdos23Certificate90H8Core.tagOK225_6, Erdos23Certificate90H8Core.tagLabel225_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host225 = 1085362885458383152997376000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host225 tags4 tags5).trans Erdos23Certificate90H8Core.number225_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host225 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host225 Erdos23Certificate90H8Core.tags225_5 Erdos23Certificate90H8Core.tagOK225_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host225 tags5).trans (hs.trans Erdos23Certificate90H8Core.number225_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host225 = -1384701936492127592908800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host225 tags6).trans Erdos23Certificate90H8Core.number225_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host225 = -1562656111464231059288575497403392000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host225 tags6).trans Erdos23Certificate90H8Core.number225_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host225 = 426329743089196799677440000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host225 tags6).trans Erdos23Certificate90H8Core.number225_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host225 = -364040811260136129208320000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host225 tags6).trans Erdos23Certificate90H8Core.number225_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host225 = 83890470371144756014080000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host225 tags6).trans Erdos23Certificate90H8Core.number225_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host225 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host225 tags6).trans Erdos23Certificate90H8Core.number225_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host225 = 105093679321414979373063211425792000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host225 tags6).trans Erdos23Certificate90H8Core.number225_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host225 = 241723185484850600322155836103976960 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host225 Erdos23Certificate90H8Core.tags225_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host225 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host225 = 1000483758520040971236439618809292800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host225 Erdos23Certificate90H8Core.tags225_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host225 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host225 = 22918960690730927385214019390668800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host225 symm Erdos23Certificate90H8Core.tags225_2 Erdos23Certificate90H8Core.tagOK225_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host225 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host225 = 577432432210385142716042195402158080 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host225 Erdos23Certificate90H8Core.tags225_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host225 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host225 = -41811077195922681965840923971440640 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host225 Erdos23Certificate90H8Core.tags225_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host225 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host225 = 57367592342917608816754872211814400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host225 symm Erdos23Certificate90H8Core.tags225_3 Erdos23Certificate90H8Core.tagOK225_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host225 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host225 = 59920565814714078255448625958236160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host225 Erdos23Certificate90H8Core.tags225_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host225 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host225 = -251498130697947441121066194653859840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host225 Erdos23Certificate90H8Core.tags225_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host225 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host225 = 32802253459532860092228817513175040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host225 Erdos23Certificate90H8Core.tags225_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host225 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host225 = 27998155735438238125771849362432000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host225 symm Erdos23Certificate90H8Core.tags225_3 Erdos23Certificate90H8Core.tagOK225_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host225 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host225 = -120023390353977163040030889895526400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host225 symm Erdos23Certificate90H8Core.tags225_3 Erdos23Certificate90H8Core.tagOK225_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host225 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number225_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host225 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host225 = -18438062143507392786549650463916800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost225
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host225 = -262886294486711707168110210589440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host225).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked226 : score (matrix 8 0x8040473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host226 = matrix 8 0x8040473 :=
    Erdos23Certificate90H8.padded_eq 0x8040473 Erdos23Certificate90H8Core.padding226 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host226 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host226 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags226_2, Erdos23Certificate90H8Core.tagOK226_2, Erdos23Certificate90H8Core.tagLabel226_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host226 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags226_3, Erdos23Certificate90H8Core.tagOK226_3, Erdos23Certificate90H8Core.tagLabel226_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host226 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags226_4, Erdos23Certificate90H8Core.tagOK226_4, Erdos23Certificate90H8Core.tagLabel226_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host226 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags226_5, Erdos23Certificate90H8Core.tagOK226_5, Erdos23Certificate90H8Core.tagLabel226_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host226 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags226_6, Erdos23Certificate90H8Core.tagOK226_6, Erdos23Certificate90H8Core.tagLabel226_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host226 = 1716494217234986480772096000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host226 tags4 tags5).trans Erdos23Certificate90H8Core.number226_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host226 = 21582950814612633600000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host226 Erdos23Certificate90H8Core.tags226_5 Erdos23Certificate90H8Core.tagOK226_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host226 tags5).trans (hs.trans Erdos23Certificate90H8Core.number226_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host226 = -1384701936492127592908800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host226 tags6).trans Erdos23Certificate90H8Core.number226_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host226 = 479988402257503728039538232183808000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host226 tags6).trans Erdos23Certificate90H8Core.number226_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host226 = -508438103440871845312612095937536000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host226 tags6).trans Erdos23Certificate90H8Core.number226_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host226 = 288903227782547677178880000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host226 tags6).trans Erdos23Certificate90H8Core.number226_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host226 = 352225085296458506711040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host226 tags6).trans Erdos23Certificate90H8Core.number226_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host226 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host226 tags6).trans Erdos23Certificate90H8Core.number226_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host226 = -40228483623524827868160000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host226 tags6).trans Erdos23Certificate90H8Core.number226_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host226 = 210146911629002382700451802371604480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host226 Erdos23Certificate90H8Core.tags226_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host226 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host226 = -937477179035371546109419055618949120 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host226 Erdos23Certificate90H8Core.tags226_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host226 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host226 = 475206553245160896382563198566400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host226 symm Erdos23Certificate90H8Core.tags226_2 Erdos23Certificate90H8Core.tagOK226_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host226 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host226 = -455230264658927026782960326617436160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host226 Erdos23Certificate90H8Core.tags226_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host226 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host226 = 9844539933192126139071857447731200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host226 Erdos23Certificate90H8Core.tags226_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host226 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host226 = -23610418219983295503668502788659200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host226 symm Erdos23Certificate90H8Core.tags226_3 Erdos23Certificate90H8Core.tagOK226_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host226 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host226 = 106650957154170543127051377496227840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host226 Erdos23Certificate90H8Core.tags226_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host226 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host226 = 395389130855389370031946032578396160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host226 Erdos23Certificate90H8Core.tags226_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host226 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host226 = 37312740439721941740074617222041600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host226 Erdos23Certificate90H8Core.tags226_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host226 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host226 = -43477455223497162778537790977228800 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host226 symm Erdos23Certificate90H8Core.tags226_3 Erdos23Certificate90H8Core.tagOK226_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host226 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host226 = -130603914365211938248292742443827200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host226 symm Erdos23Certificate90H8Core.tags226_3 Erdos23Certificate90H8Core.tagOK226_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host226 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number226_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host226 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host226 = -95508544884582577664556989275449600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost226
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host226 = -262929993267262240475021160710400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host226).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked227 : score (matrix 8 0x80473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host227 = matrix 8 0x80473 :=
    Erdos23Certificate90H8.padded_eq 0x80473 Erdos23Certificate90H8Core.padding227 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host227 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host227 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags227_2, Erdos23Certificate90H8Core.tagOK227_2, Erdos23Certificate90H8Core.tagLabel227_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host227 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags227_3, Erdos23Certificate90H8Core.tagOK227_3, Erdos23Certificate90H8Core.tagLabel227_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host227 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags227_4, Erdos23Certificate90H8Core.tagOK227_4, Erdos23Certificate90H8Core.tagLabel227_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host227 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags227_5, Erdos23Certificate90H8Core.tagOK227_5, Erdos23Certificate90H8Core.tagLabel227_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host227 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags227_6, Erdos23Certificate90H8Core.tagOK227_6, Erdos23Certificate90H8Core.tagLabel227_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host227 = 1183582739557215999783936000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host227 tags4 tags5).trans Erdos23Certificate90H8Core.number227_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host227 = 38849311466302740480000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host227 Erdos23Certificate90H8Core.tags227_5 Erdos23Certificate90H8Core.tagOK227_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host227 tags5).trans (hs.trans Erdos23Certificate90H8Core.number227_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host227 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host227 tags6).trans Erdos23Certificate90H8Core.number227_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host227 = -744270697941397751900160000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host227 tags6).trans Erdos23Certificate90H8Core.number227_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host227 = 438538141900253383063006852343808000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host227 tags6).trans Erdos23Certificate90H8Core.number227_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host227 = -135859676191199466992640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host227 tags6).trans Erdos23Certificate90H8Core.number227_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host227 = -143925554234925915217920000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host227 tags6).trans Erdos23Certificate90H8Core.number227_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host227 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host227 tags6).trans Erdos23Certificate90H8Core.number227_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host227 = -404156932216662381926400000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host227 tags6).trans Erdos23Certificate90H8Core.number227_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host227 = 311803107359932521115772491462625280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host227 Erdos23Certificate90H8Core.tags227_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host227 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host227 = 40628330866677290166946758534082560 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host227 Erdos23Certificate90H8Core.tags227_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host227 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host227 = -43185470976406079898950715826176000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host227 symm Erdos23Certificate90H8Core.tags227_2 Erdos23Certificate90H8Core.tagOK227_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host227 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host227 = 50871109214704913669212357754511360 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host227 Erdos23Certificate90H8Core.tags227_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host227 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host227 = 35498438264836861688717236152483840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host227 Erdos23Certificate90H8Core.tags227_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host227 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host227 = -117342041360288427948101155216128000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host227 symm Erdos23Certificate90H8Core.tags227_3 Erdos23Certificate90H8Core.tagOK227_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host227 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host227 = 1491516892935533194890625936048803840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host227 Erdos23Certificate90H8Core.tags227_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host227 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host227 = -53352786675122998497963889212948480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host227 Erdos23Certificate90H8Core.tags227_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host227 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host227 = -145313792520826379087257937420759040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host227 Erdos23Certificate90H8Core.tags227_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host227 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host227 = 57178066595834709629166416601139200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host227 symm Erdos23Certificate90H8Core.tags227_3 Erdos23Certificate90H8Core.tagOK227_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host227 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host227 = -205716918326952360560515980912230400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host227 symm Erdos23Certificate90H8Core.tags227_3 Erdos23Certificate90H8Core.tagOK227_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host227 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number227_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host227 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host227 = -178969743448956269309066404085740800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost227
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host227 = -263047591866720713352033776528640 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host227).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked228 : score (matrix 8 0x2080473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host228 = matrix 8 0x2080473 :=
    Erdos23Certificate90H8.padded_eq 0x2080473 Erdos23Certificate90H8Core.padding228 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host228 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host228 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags228_2, Erdos23Certificate90H8Core.tagOK228_2, Erdos23Certificate90H8Core.tagLabel228_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host228 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags228_3, Erdos23Certificate90H8Core.tagOK228_3, Erdos23Certificate90H8Core.tagLabel228_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host228 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags228_4, Erdos23Certificate90H8Core.tagOK228_4, Erdos23Certificate90H8Core.tagLabel228_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host228 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags228_5, Erdos23Certificate90H8Core.tagOK228_5, Erdos23Certificate90H8Core.tagLabel228_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host228 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags228_6, Erdos23Certificate90H8Core.tagOK228_6, Erdos23Certificate90H8Core.tagLabel228_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host228 = 807636557314757160410112000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host228 tags4 tags5).trans Erdos23Certificate90H8Core.number228_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host228 = -25899540977535160320000000000000000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host228 Erdos23Certificate90H8Core.tags228_5 Erdos23Certificate90H8Core.tagOK228_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host228 tags5).trans (hs.trans Erdos23Certificate90H8Core.number228_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host228 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host228 tags6).trans Erdos23Certificate90H8Core.number228_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host228 = -1143235427240647691596800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host228 tags6).trans Erdos23Certificate90H8Core.number228_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host228 = -981717955098743178075295606371840000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host228 tags6).trans Erdos23Certificate90H8Core.number228_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host228 = 2381368545245494729774080000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host228 tags6).trans Erdos23Certificate90H8Core.number228_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host228 = -348014968311156779888640000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host228 tags6).trans Erdos23Certificate90H8Core.number228_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host228 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host228 tags6).trans Erdos23Certificate90H8Core.number228_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host228 = 1345352707442779413396480000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host228 tags6).trans Erdos23Certificate90H8Core.number228_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host228 = -458504688621229236865976637725982720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host228 Erdos23Certificate90H8Core.tags228_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host228 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host228 = 425668856901220199847401877739622400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host228 Erdos23Certificate90H8Core.tags228_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host228 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host228 = 12195771764041882975608376860672000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host228 symm Erdos23Certificate90H8Core.tags228_2 Erdos23Certificate90H8Core.tagOK228_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host228 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host228 = -59881134693940194780783494919659520 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host228 Erdos23Certificate90H8Core.tags228_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host228 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host228 = 45697309039797593787185200465121280 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host228 Erdos23Certificate90H8Core.tags228_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host228 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host228 = -43781412745167637585171451025254400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host228 symm Erdos23Certificate90H8Core.tags228_3 Erdos23Certificate90H8Core.tagOK228_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host228 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host228 = -324975803777974397429265972103188480 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host228 Erdos23Certificate90H8Core.tags228_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host228 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host228 = -102032431924296129335370253045923840 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host228 Erdos23Certificate90H8Core.tags228_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host228 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host228 = 21986365085869437867596261458206720 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host228 Erdos23Certificate90H8Core.tags228_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host228 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host228 = -179845038205954355419438488238080000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host228 symm Erdos23Certificate90H8Core.tags228_3 Erdos23Certificate90H8Core.tagOK228_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host228 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host228 = -322201323489986038727564472365875200 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host228 symm Erdos23Certificate90H8Core.tags228_3 Erdos23Certificate90H8Core.tagOK228_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host228 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number228_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host228 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host228 = -1050079319532216011434840639161120000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost228
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host228 = -262931824886393400683298433301760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host228).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked229 : score (matrix 8 0x4080473) < 0 := by
  have padded : Erdos23Certificate90H8Core.host229 = matrix 8 0x4080473 :=
    Erdos23Certificate90H8.padded_eq 0x4080473 Erdos23Certificate90H8Core.padding229 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host229 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host229 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags229_2, Erdos23Certificate90H8Core.tagOK229_2, Erdos23Certificate90H8Core.tagLabel229_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host229 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags229_3, Erdos23Certificate90H8Core.tagOK229_3, Erdos23Certificate90H8Core.tagLabel229_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host229 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags229_4, Erdos23Certificate90H8Core.tagOK229_4, Erdos23Certificate90H8Core.tagLabel229_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host229 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags229_5, Erdos23Certificate90H8Core.tagOK229_5, Erdos23Certificate90H8Core.tagLabel229_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host229 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags229_6, Erdos23Certificate90H8Core.tagOK229_6, Erdos23Certificate90H8Core.tagLabel229_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host229 = 597096893674835410526208000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host229 tags4 tags5).trans Erdos23Certificate90H8Core.number229_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host229 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.fastPlain2Pure_eq Erdos23Certificate90H8Core.host229 Erdos23Certificate90H8Core.tags229_5 Erdos23Certificate90H8Core.tagOK229_5).symm
    exact (blockEq1 Erdos23Certificate90H8Core.host229 tags5).trans (hs.trans Erdos23Certificate90H8Core.number229_Pairs1)
  have bb2 : block2 Erdos23Certificate90H8Core.host229 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host229 tags6).trans Erdos23Certificate90H8Core.number229_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host229 = -1947421013500391479142400000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host229 tags6).trans Erdos23Certificate90H8Core.number229_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host229 = 22807553301526554804327020310528000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host229 tags6).trans Erdos23Certificate90H8Core.number229_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host229 = 3220521441335213841124008811250688000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host229 tags6).trans Erdos23Certificate90H8Core.number229_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host229 = -1295040726173024634101760000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host229 tags6).trans Erdos23Certificate90H8Core.number229_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host229 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host229 tags6).trans Erdos23Certificate90H8Core.number229_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host229 = -93501379342968265912320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host229 tags6).trans Erdos23Certificate90H8Core.number229_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host229 = 718184392491945569649905108359065600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK38 Erdos23Certificate90H8Core.host229 Erdos23Certificate90H8Core.tags229_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host229 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host229 = -500129502703709512905013405593047040 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK41 Erdos23Certificate90H8Core.host229 Erdos23Certificate90H8Core.tags229_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host229 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host229 = -48510227166999705011012982128640000 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK44 Erdos23Certificate90H8Core.host229 symm Erdos23Certificate90H8Core.tags229_2 Erdos23Certificate90H8Core.tagOK229_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host229 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host229 = -462273369958799027862087825923420160 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK46 Erdos23Certificate90H8Core.host229 Erdos23Certificate90H8Core.tags229_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host229 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host229 = -100115561630755373186569886458183680 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK47 Erdos23Certificate90H8Core.host229 Erdos23Certificate90H8Core.tags229_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host229 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host229 = -113373220582188957325616828634009600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK48 Erdos23Certificate90H8Core.host229 symm Erdos23Certificate90H8Core.tags229_3 Erdos23Certificate90H8Core.tagOK229_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host229 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host229 = 409972157709866473041449437214269440 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK49 Erdos23Certificate90H8Core.host229 Erdos23Certificate90H8Core.tags229_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host229 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host229 = -154281357120859727983889971086950400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.halfFastOK50 Erdos23Certificate90H8Core.host229 Erdos23Certificate90H8Core.tags229_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host229 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host229 = -26350463766314918235636169767782400 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.boostFastOK51 Erdos23Certificate90H8Core.host229 Erdos23Certificate90H8Core.tags229_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host229 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host229 = 32460633654863302159205925460377600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK53 Erdos23Certificate90H8Core.host229 symm Erdos23Certificate90H8Core.tags229_3 Erdos23Certificate90H8Core.tagOK229_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host229 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host229 = -549227324013789699732726211697049600 := by
    have hs := congrArg (fun z : ℤ => z + 0) (Erdos23Certificate90H8Core.quadFastOK54 Erdos23Certificate90H8Core.host229 symm Erdos23Certificate90H8Core.tags229_3 Erdos23Certificate90H8Core.tagOK229_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host229 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number229_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host229 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host229 = 288917924567823608225468923332864000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost229
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host229 = -263149223726541868460055361290240 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host229).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
