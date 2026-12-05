import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost060Pairs
import Erdos23Certificate90H8CoreHost060Grams
import Erdos23Certificate90H8WideWindow060
import Erdos23Certificate90H8CoreHost061Pairs
import Erdos23Certificate90H8CoreHost061Grams
import Erdos23Certificate90H8CoreHost062Pairs
import Erdos23Certificate90H8CoreHost062Grams
import Erdos23Certificate90H8CoreHost063Pairs
import Erdos23Certificate90H8CoreHost063Grams
import Erdos23Certificate90H8CoreHost064Pairs
import Erdos23Certificate90H8CoreHost064Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked60 : score (matrix 8 0x4108b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host60 = matrix 8 0x4108b :=
    Erdos23Certificate90H8.padded_eq 0x4108b Erdos23Certificate90H8Core.padding60 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host60 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host60 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags60_2, Erdos23Certificate90H8Core.tagOK60_2, Erdos23Certificate90H8Core.tagLabel60_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host60 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags60_3, Erdos23Certificate90H8Core.tagOK60_3, Erdos23Certificate90H8Core.tagLabel60_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host60 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags60_4, Erdos23Certificate90H8Core.tagOK60_4, Erdos23Certificate90H8Core.tagLabel60_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host60 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags60_5, Erdos23Certificate90H8Core.tagOK60_5, Erdos23Certificate90H8Core.tagLabel60_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host60 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags60_6, Erdos23Certificate90H8Core.tagOK60_6, Erdos23Certificate90H8Core.tagLabel60_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host60 = -370223561083425655237632000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host60 tags4 tags5).trans Erdos23Certificate90H8Core.number60_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host60 = 64748852443837900800000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host60 tags5).trans Erdos23Certificate90H8Core.number60_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host60 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host60 tags6).trans Erdos23Certificate90H8Core.number60_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host60 = -1498846776093041497436160000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host60 tags6).trans Erdos23Certificate90H8Core.number60_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host60 = 153188331884905384488960000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host60 tags6).trans Erdos23Certificate90H8Core.number60_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host60 = -721392832873412275570242637036032000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host60 tags6).trans Erdos23Certificate90H8Core.number60_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host60 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host60 tags6).trans Erdos23Certificate90H8Core.number60_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host60 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host60 tags6).trans Erdos23Certificate90H8Core.number60_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host60 = -1058018197051189226603520000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host60 tags6).trans Erdos23Certificate90H8Core.number60_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host60 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host60 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host60 = -359286442358054900296354740939939840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host60 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host60 = 3992232849689900863591798844620800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host60 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host60 = 3898012444235848514963458284409405440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host60 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host60 = -22526314985312125171212578017628160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host60 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host60 = -358531235892963666309427934976000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host60 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host60 = -892925169959026195145070330881617920 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host60 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host60 = 468545122531330831210357893204910080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host60 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host60 = 14087276191289965390881807086945280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host60 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host60 = 128756903665978964983308085110988800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host60 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host60 = -148417811752385358762808960578355200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host60 Erdos23Certificate90H8Core.tags60_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host60 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number60_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host60 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host60 = 340401252982800116640525254206560000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost60
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host60 = -263220606058618548227552525118720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host60).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked61 : score (matrix 8 0x204108b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host61 = matrix 8 0x204108b :=
    Erdos23Certificate90H8.padded_eq 0x204108b Erdos23Certificate90H8Core.padding61 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host61 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host61 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags61_2, Erdos23Certificate90H8Core.tagOK61_2, Erdos23Certificate90H8Core.tagLabel61_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host61 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags61_3, Erdos23Certificate90H8Core.tagOK61_3, Erdos23Certificate90H8Core.tagLabel61_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host61 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags61_4, Erdos23Certificate90H8Core.tagOK61_4, Erdos23Certificate90H8Core.tagLabel61_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host61 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags61_5, Erdos23Certificate90H8Core.tagOK61_5, Erdos23Certificate90H8Core.tagLabel61_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host61 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags61_6, Erdos23Certificate90H8Core.tagOK61_6, Erdos23Certificate90H8Core.tagLabel61_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host61 = -512534293808083356902400000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host61 tags4 tags5).trans Erdos23Certificate90H8Core.number61_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host61 = 0 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host61 tags5).trans Erdos23Certificate90H8Core.number61_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host61 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host61 tags6).trans Erdos23Certificate90H8Core.number61_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host61 = -1947183138829132853806080000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host61 tags6).trans Erdos23Certificate90H8Core.number61_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host61 = 919279985226230353904640000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host61 tags6).trans Erdos23Certificate90H8Core.number61_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host61 = 782729052964616707656864265253376000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host61 tags6).trans Erdos23Certificate90H8Core.number61_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host61 = -725444016572884971479040000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host61 tags6).trans Erdos23Certificate90H8Core.number61_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host61 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host61 tags6).trans Erdos23Certificate90H8Core.number61_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host61 = -73301436623965602824137725714432000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host61 tags6).trans Erdos23Certificate90H8Core.number61_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host61 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host61 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host61 = -184936575624664831895514435293491200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host61 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host61 = -19987155269138895826954321443225600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host61 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host61 = 1233434541319107420436763273681448960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host61 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host61 = 22908706280854711617095903975239680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host61 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host61 = -2702487146430973869315197676288000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host61 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host61 = 340734159579086387968187848623943680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host61 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host61 = 330772997370546137860600633651630080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host61 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host61 = 24027454091256971050446783819494400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host61 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host61 = 73549892068004446387345335064320000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host61 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host61 = -111511920827897695942119349213593600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host61 Erdos23Certificate90H8Core.tags61_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host61 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number61_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host61 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host61 = -150099032231152099584221134627948800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost61
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host61 = -263268033648145247838119899526400 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host61).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked62 : score (matrix 8 0x8108b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host62 = matrix 8 0x8108b :=
    Erdos23Certificate90H8.padded_eq 0x8108b Erdos23Certificate90H8Core.padding62 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host62 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host62 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags62_2, Erdos23Certificate90H8Core.tagOK62_2, Erdos23Certificate90H8Core.tagLabel62_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host62 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags62_3, Erdos23Certificate90H8Core.tagOK62_3, Erdos23Certificate90H8Core.tagLabel62_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host62 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags62_4, Erdos23Certificate90H8Core.tagOK62_4, Erdos23Certificate90H8Core.tagLabel62_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host62 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags62_5, Erdos23Certificate90H8Core.tagOK62_5, Erdos23Certificate90H8Core.tagLabel62_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host62 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags62_6, Erdos23Certificate90H8Core.tagOK62_6, Erdos23Certificate90H8Core.tagLabel62_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host62 = 117875591625954982127616000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host62 tags4 tags5).trans Erdos23Certificate90H8Core.number62_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host62 = 56115672117992847360000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host62 tags5).trans Erdos23Certificate90H8Core.number62_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host62 = -1568569207228713014814720000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host62 tags6).trans Erdos23Certificate90H8Core.number62_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host62 = -1469181990971217440332800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host62 tags6).trans Erdos23Certificate90H8Core.number62_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host62 = 753188522076907998681600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host62 tags6).trans Erdos23Certificate90H8Core.number62_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host62 = -170378236079865400688640000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host62 tags6).trans Erdos23Certificate90H8Core.number62_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host62 = 134675855017307500216320000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host62 tags6).trans Erdos23Certificate90H8Core.number62_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host62 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host62 tags6).trans Erdos23Certificate90H8Core.number62_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host62 = -502614247781258134045668862857216000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host62 tags6).trans Erdos23Certificate90H8Core.number62_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host62 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host62 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host62 = -57599206800758146669756123337932800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host62 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host62 = 5389612330929353124885269898854400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host62 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host62 = 916257111288090021023642165584650240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host62 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host62 = -35997997964718529948292187988684800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host62 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host62 = 20954466410285358721824039370137600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host62 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host62 = 1457087954021046020463453860694220800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host62 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host62 = 112130908369856611562162395929600000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host62 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host62 = -93255446174618353558597216456396800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host62 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host62 = 44308364527332702971344217066342400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host62 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host62 = 11296966876256305114697684061388800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host62 Erdos23Certificate90H8Core.tags62_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host62 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number62_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host62 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host62 = 268052085038967328301426359293312000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost62
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host62 = -263223300221990389502398741724160 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host62).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked63 : score (matrix 8 0x208108b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host63 = matrix 8 0x208108b :=
    Erdos23Certificate90H8.padded_eq 0x208108b Erdos23Certificate90H8Core.padding63 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host63 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host63 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags63_2, Erdos23Certificate90H8Core.tagOK63_2, Erdos23Certificate90H8Core.tagLabel63_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host63 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags63_3, Erdos23Certificate90H8Core.tagOK63_3, Erdos23Certificate90H8Core.tagLabel63_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host63 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags63_4, Erdos23Certificate90H8Core.tagOK63_4, Erdos23Certificate90H8Core.tagLabel63_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host63 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags63_5, Erdos23Certificate90H8Core.tagOK63_5, Erdos23Certificate90H8Core.tagLabel63_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host63 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags63_6, Erdos23Certificate90H8Core.tagOK63_6, Erdos23Certificate90H8Core.tagLabel63_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host63 = 579103549211337299702784000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host63 tags4 tags5).trans Erdos23Certificate90H8Core.number63_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host63 = 38849311466302740480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host63 tags5).trans Erdos23Certificate90H8Core.number63_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host63 = -1476635571860420303861760000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host63 tags6).trans Erdos23Certificate90H8Core.number63_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host63 = -498419028801912837229505448390144000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host63 tags6).trans Erdos23Certificate90H8Core.number63_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host63 = 667147024740456128759751547416576000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host63 tags6).trans Erdos23Certificate90H8Core.number63_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host63 = -231308201300479517491200000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host63 tags6).trans Erdos23Certificate90H8Core.number63_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host63 = 214085280778642779770880000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host63 tags6).trans Erdos23Certificate90H8Core.number63_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host63 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host63 tags6).trans Erdos23Certificate90H8Core.number63_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host63 = 196111924498243599982365985265664000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host63 tags6).trans Erdos23Certificate90H8Core.number63_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host63 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host63 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host63 = 537435776702467424182620402226391040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host63 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host63 = 71389186074271074242330082916761600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host63 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host63 = -462474066221780942535945946610135040 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host63 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host63 = -51846006562777225763941181990400000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host63 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host63 = 59845563322311466709670622584268800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host63 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host63 = 803446264521793186855740865775738880 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host63 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host63 = 529145713334462178137581721179422720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host63 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host63 = 5842283331990007869465830403072000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host63 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host63 = -90091323128821148136685698194995200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host63 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host63 = -237264938313268912138165353902899200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host63 Erdos23Certificate90H8Core.tags63_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host63 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number63_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host63 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host63 = -654625926868594626171290900817273600 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost63
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host63 = -263185075777626635303472137952000 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host63).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked64 : score (matrix 8 0x408108b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host64 = matrix 8 0x408108b :=
    Erdos23Certificate90H8.padded_eq 0x408108b Erdos23Certificate90H8Core.padding64 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host64 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host64 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags64_2, Erdos23Certificate90H8Core.tagOK64_2, Erdos23Certificate90H8Core.tagLabel64_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host64 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags64_3, Erdos23Certificate90H8Core.tagOK64_3, Erdos23Certificate90H8Core.tagLabel64_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host64 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags64_4, Erdos23Certificate90H8Core.tagOK64_4, Erdos23Certificate90H8Core.tagLabel64_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host64 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags64_5, Erdos23Certificate90H8Core.tagOK64_5, Erdos23Certificate90H8Core.tagLabel64_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host64 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags64_6, Erdos23Certificate90H8Core.tagOK64_6, Erdos23Certificate90H8Core.tagLabel64_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host64 = -706377346815770823739392000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host64 tags4 tags5).trans Erdos23Certificate90H8Core.number64_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host64 = 56115672117992847360000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host64 tags5).trans Erdos23Certificate90H8Core.number64_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host64 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host64 tags6).trans Erdos23Certificate90H8Core.number64_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host64 = -1008974856590278098554880000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host64 tags6).trans Erdos23Certificate90H8Core.number64_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host64 = -513023511095376795267627261104640000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host64 tags6).trans Erdos23Certificate90H8Core.number64_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host64 = -175009679555875253563149901209600000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host64 tags6).trans Erdos23Certificate90H8Core.number64_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host64 = 234796715357648085734400000000000000 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host64 tags6).trans Erdos23Certificate90H8Core.number64_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host64 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host64 tags6).trans Erdos23Certificate90H8Core.number64_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host64 = -668600812636285056424661088479232000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host64 tags6).trans Erdos23Certificate90H8Core.number64_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host64 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host64 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host64 = 160432954749798781615600616746260480 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host64 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host64 = -18526376105101530793099195711488000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host64 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host64 = 100587379473474767849987636450918400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host64 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host64 = -5660504722054296360870094023168000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host64 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host64 = -45210961512874550704675829404262400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host64 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host64 = 942067280414610661830426605979832320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host64 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host64 = 701532255124411498413072995757834240 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host64 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host64 = 21536768341116605755888280088376320 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host64 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host64 = 73506252908334535174713050870169600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host64 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host64 = 24733941169612976697024492414566400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host64 Erdos23Certificate90H8Core.tags64_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host64 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number64_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host64 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host64 = 825811859392530067865506764036787200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost64
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host64 = -262969984085577111734927587645440 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host64).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
