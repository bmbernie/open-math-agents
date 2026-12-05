import Erdos23Certificate90H8BlockAssembly
import Erdos23Certificate90H8HostPadding
import Erdos23Certificate90H8CoreHost040Pairs
import Erdos23Certificate90H8CoreHost040Grams
import Erdos23Certificate90H8WideWindow030
import Erdos23Certificate90H8CoreHost041Pairs
import Erdos23Certificate90H8CoreHost041Grams
import Erdos23Certificate90H8CoreHost042Pairs
import Erdos23Certificate90H8CoreHost042Grams
import Erdos23Certificate90H8CoreHost043Pairs
import Erdos23Certificate90H8CoreHost043Grams
import Erdos23Certificate90H8CoreHost044Pairs
import Erdos23Certificate90H8CoreHost044Grams

namespace Erdos23Certificate90H8
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erdos23Enumeration

theorem checked40 : score (matrix 8 0x801044b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host40 = matrix 8 0x801044b :=
    Erdos23Certificate90H8.padded_eq 0x801044b Erdos23Certificate90H8Core.padding40 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host40 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host40 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags40_2, Erdos23Certificate90H8Core.tagOK40_2, Erdos23Certificate90H8Core.tagLabel40_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host40 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags40_3, Erdos23Certificate90H8Core.tagOK40_3, Erdos23Certificate90H8Core.tagLabel40_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host40 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags40_4, Erdos23Certificate90H8Core.tagOK40_4, Erdos23Certificate90H8Core.tagLabel40_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host40 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags40_5, Erdos23Certificate90H8Core.tagOK40_5, Erdos23Certificate90H8Core.tagLabel40_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host40 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags40_6, Erdos23Certificate90H8Core.tagOK40_6, Erdos23Certificate90H8Core.tagLabel40_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host40 = 2207547479464500074711040000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host40 tags4 tags5).trans Erdos23Certificate90H8Core.number40_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host40 = -194246557331513702400000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host40 tags5).trans Erdos23Certificate90H8Core.number40_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host40 = -503506414388774430627840000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host40 tags6).trans Erdos23Certificate90H8Core.number40_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host40 = -417082312529853498944598055458816000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host40 tags6).trans Erdos23Certificate90H8Core.number40_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host40 = -436192124038249028567040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host40 tags6).trans Erdos23Certificate90H8Core.number40_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host40 = -893639489902340379770880000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host40 tags6).trans Erdos23Certificate90H8Core.number40_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host40 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host40 tags6).trans Erdos23Certificate90H8Core.number40_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host40 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host40 tags6).trans Erdos23Certificate90H8Core.number40_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host40 = -1095064777720151082915840000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host40 tags6).trans Erdos23Certificate90H8Core.number40_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host40 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host40 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host40 = 1187672531955834712596582699104256000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host40 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host40 = -167960560135183474441165238196633600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host40 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host40 = -459664357384688877343380935282319360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host40 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host40 = 97006123005559459691405228997672960 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host40 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host40 = 18093027458294104530005408648908800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host40 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host40 = -2093145148906482520339518445813186560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host40 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host40 = -37493683903677475440121117623091200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host40 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host40 = 148126444257278223209176194271334400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host40 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host40 = 61302694212168060848126308484198400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host40 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host40 = 920945849369394501947498655802982400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host40 Erdos23Certificate90H8Core.tags40_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host40 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number40_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host40 = -2969714694951300725130240000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host40 = 4626752978379802371650396927823744000 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost40
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host40 = -262993089383686736392369240949760 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host40).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked41 : score (matrix 8 0x84b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host41 = matrix 8 0x84b :=
    Erdos23Certificate90H8.padded_eq 0x84b Erdos23Certificate90H8Core.padding41 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host41 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host41 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags41_2, Erdos23Certificate90H8Core.tagOK41_2, Erdos23Certificate90H8Core.tagLabel41_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host41 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags41_3, Erdos23Certificate90H8Core.tagOK41_3, Erdos23Certificate90H8Core.tagLabel41_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host41 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags41_4, Erdos23Certificate90H8Core.tagOK41_4, Erdos23Certificate90H8Core.tagLabel41_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host41 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags41_5, Erdos23Certificate90H8Core.tagOK41_5, Erdos23Certificate90H8Core.tagLabel41_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host41 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags41_6, Erdos23Certificate90H8Core.tagOK41_6, Erdos23Certificate90H8Core.tagLabel41_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host41 = -47832785134319719683072000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host41 tags4 tags5).trans Erdos23Certificate90H8Core.number41_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host41 = -146764065539365908480000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host41 tags5).trans Erdos23Certificate90H8Core.number41_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host41 = -3613898809202100370237440000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host41 tags6).trans Erdos23Certificate90H8Core.number41_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host41 = 552902416572054497034240000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host41 tags6).trans Erdos23Certificate90H8Core.number41_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host41 = 311941405260153812183040000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host41 tags6).trans Erdos23Certificate90H8Core.number41_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host41 = 0 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host41 tags6).trans Erdos23Certificate90H8Core.number41_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host41 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host41 tags6).trans Erdos23Certificate90H8Core.number41_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host41 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host41 tags6).trans Erdos23Certificate90H8Core.number41_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host41 = -1007292149006594494095360000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host41 tags6).trans Erdos23Certificate90H8Core.number41_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host41 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host41 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host41 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host41 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host41 = 13405024666100123412446084250009600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host41 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host41 = 3098367887464362597968619160642990080 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host41 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host41 = 125679116140784723313616058412687360 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host41 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host41 = 65686671063423288902803048519219200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host41 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host41 = 158952098198595861127330434378915840 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host41 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host41 = 2140234899936169151366525204414668800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host41 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host41 = 371470032073783290404992898554214400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host41 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host41 = 66235900655130233091520941680025600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host41 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host41 = 188669666279674805107491578098483200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host41 Erdos23Certificate90H8Core.tags41_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host41 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number41_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host41 = -4120210748777369156951040000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host41 = 1842190298499776769583737454137427200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost41
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host41 = -263140849740495950549136911358720 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host41).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked42 : score (matrix 8 0x1084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host42 = matrix 8 0x1084b :=
    Erdos23Certificate90H8.padded_eq 0x1084b Erdos23Certificate90H8Core.padding42 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host42 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host42 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags42_2, Erdos23Certificate90H8Core.tagOK42_2, Erdos23Certificate90H8Core.tagLabel42_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host42 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags42_3, Erdos23Certificate90H8Core.tagOK42_3, Erdos23Certificate90H8Core.tagLabel42_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host42 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags42_4, Erdos23Certificate90H8Core.tagOK42_4, Erdos23Certificate90H8Core.tagLabel42_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host42 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags42_5, Erdos23Certificate90H8Core.tagOK42_5, Erdos23Certificate90H8Core.tagLabel42_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host42 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags42_6, Erdos23Certificate90H8Core.tagOK42_6, Erdos23Certificate90H8Core.tagLabel42_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host42 = -686958286183615967431680000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host42 tags4 tags5).trans Erdos23Certificate90H8Core.number42_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host42 = -353960393359647191040000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host42 tags5).trans Erdos23Certificate90H8Core.number42_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host42 = -2250245486386335938734080000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host42 tags6).trans Erdos23Certificate90H8Core.number42_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host42 = -980117236419933356236800000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host42 tags6).trans Erdos23Certificate90H8Core.number42_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host42 = -249488677006725770127360000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host42 tags6).trans Erdos23Certificate90H8Core.number42_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host42 = -2187179114724414071331840000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host42 tags6).trans Erdos23Certificate90H8Core.number42_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host42 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host42 tags6).trans Erdos23Certificate90H8Core.number42_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host42 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host42 tags6).trans Erdos23Certificate90H8Core.number42_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host42 = -2490647409271436739287040000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host42 tags6).trans Erdos23Certificate90H8Core.number42_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host42 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host42 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host42 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host42 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host42 = 70646583464029564846646539552358400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host42 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host42 = 903295209140886028189710119666688000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host42 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host42 = -236627010678281468060513219929989120 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host42 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host42 = 92251294265890509408476418763008000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host42 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host42 = -3763500704379697799091361634130493440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host42 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host42 = -67536072442477390056012341132083200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host42 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host42 = 105572273147231105615011604650183680 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host42 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host42 = -318083970261491637420924002632089600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host42 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host42 = -421538571998300286357776794563379200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host42 Erdos23Certificate90H8Core.tags42_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host42 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number42_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host42 = 16570312690353405341783040000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host42 = -3736458394950976307081446036357267200 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost42
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host42 = -263277691891372413949346113063680 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host42).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked43 : score (matrix 8 0x41084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host43 = matrix 8 0x41084b :=
    Erdos23Certificate90H8.padded_eq 0x41084b Erdos23Certificate90H8Core.padding43 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host43 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host43 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags43_2, Erdos23Certificate90H8Core.tagOK43_2, Erdos23Certificate90H8Core.tagLabel43_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host43 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags43_3, Erdos23Certificate90H8Core.tagOK43_3, Erdos23Certificate90H8Core.tagLabel43_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host43 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags43_4, Erdos23Certificate90H8Core.tagOK43_4, Erdos23Certificate90H8Core.tagLabel43_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host43 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags43_5, Erdos23Certificate90H8Core.tagOK43_5, Erdos23Certificate90H8Core.tagLabel43_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host43 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags43_6, Erdos23Certificate90H8Core.tagOK43_6, Erdos23Certificate90H8Core.tagLabel43_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host43 = -1505974369026017287305216000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host43 tags4 tags5).trans Erdos23Certificate90H8Core.number43_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host43 = -543890360528238366720000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host43 tags5).trans Erdos23Certificate90H8Core.number43_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host43 = 0 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host43 tags6).trans Erdos23Certificate90H8Core.number43_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host43 = -3187305391449269325312000000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host43 tags6).trans Erdos23Certificate90H8Core.number43_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host43 = -654288186057373542850560000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host43 tags6).trans Erdos23Certificate90H8Core.number43_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host43 = -5881039958533716452044800000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host43 tags6).trans Erdos23Certificate90H8Core.number43_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host43 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host43 tags6).trans Erdos23Certificate90H8Core.number43_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host43 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host43 tags6).trans Erdos23Certificate90H8Core.number43_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host43 = -1314370044397949321502720000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host43 tags6).trans Erdos23Certificate90H8Core.number43_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host43 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host43 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host43 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host43 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host43 = -17195980839294374920422700145049600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host43 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host43 = 2953950407380783665188982937799516160 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host43 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host43 = 45850737201879529776722989584384000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host43 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host43 = 93953156553034789679151095963750400 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host43 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host43 = -3034801230520682567326462702366187520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host43 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host43 = 6799568598373218336670498842397409280 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host43 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host43 = 400385182805034285102105015221760000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host43 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host43 = -418778932467991308962445611512012800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host43 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host43 = -1209356943101422416110715477884928000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host43 Erdos23Certificate90H8Core.tags43_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host43 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number43_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host43 = 16538955664460557664286720000000000000 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host43 = -9065925864432869438541796568254886400 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost43
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host43 = -263514580316130892958179196244480 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host43).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

theorem checked44 : score (matrix 8 0x81084b) < 0 := by
  have padded : Erdos23Certificate90H8Core.host44 = matrix 8 0x81084b :=
    Erdos23Certificate90H8.padded_eq 0x81084b Erdos23Certificate90H8Core.padding44 (by decide +kernel)
  have symm : Symmetric Erdos23Certificate90H8Core.host44 := by rw [padded]; exact fun x y => adj_symm _ _ _
  let tags2 : RootTagSource Erdos23Certificate90H8Core.host44 2 Erdos23Certificate90H8Core.models2 :=
    ⟨Erdos23Certificate90H8Core.tags44_2, Erdos23Certificate90H8Core.tagOK44_2, Erdos23Certificate90H8Core.tagLabel44_2⟩
  let tags3 : RootTagSource Erdos23Certificate90H8Core.host44 3 Erdos23Certificate90H8Core.models3 :=
    ⟨Erdos23Certificate90H8Core.tags44_3, Erdos23Certificate90H8Core.tagOK44_3, Erdos23Certificate90H8Core.tagLabel44_3⟩
  let tags4 : RootTagSource Erdos23Certificate90H8Core.host44 4 Erdos23Certificate103R1H8Core.models4 :=
    ⟨Erdos23Certificate90H8Core.tags44_4, Erdos23Certificate90H8Core.tagOK44_4, Erdos23Certificate90H8Core.tagLabel44_4⟩
  let tags5 : RootTagSource Erdos23Certificate90H8Core.host44 5 Erdos23Certificate103R1H8Core.models5 :=
    ⟨Erdos23Certificate90H8Core.tags44_5, Erdos23Certificate90H8Core.tagOK44_5, Erdos23Certificate90H8Core.tagLabel44_5⟩
  let tags6 : RootTagSource Erdos23Certificate90H8Core.host44 6 Erdos23Certificate103R1H8Core.models6 :=
    ⟨Erdos23Certificate90H8Core.tags44_6, Erdos23Certificate90H8Core.tagOK44_6, Erdos23Certificate90H8Core.tagLabel44_6⟩
  have bb0 : block0 Erdos23Certificate90H8Core.host44 = 291306917899964202356736000000000000 := by
    exact (blockEq0 Erdos23Certificate90H8Core.host44 tags4 tags5).trans Erdos23Certificate90H8Core.number44_Pairs0
  have bb1 : block1 Erdos23Certificate90H8Core.host44 = -107914754073063168000000000000000000 := by
    exact (blockEq1 Erdos23Certificate90H8Core.host44 tags5).trans Erdos23Certificate90H8Core.number44_Pairs1
  have bb2 : block2 Erdos23Certificate90H8Core.host44 = 8068272582040366600396800000000000000 := by
    exact (blockEq2 Erdos23Certificate90H8Core.host44 tags6).trans Erdos23Certificate90H8Core.number44_Pairs2
  have bb3 : block3 Erdos23Certificate90H8Core.host44 = -2187989410761164946862080000000000000 := by
    exact (blockEq3 Erdos23Certificate90H8Core.host44 tags6).trans Erdos23Certificate90H8Core.number44_Pairs3
  have bb4 : block4 Erdos23Certificate90H8Core.host44 = -119388112359815500185600000000000000 := by
    exact (blockEq4 Erdos23Certificate90H8Core.host44 tags6).trans Erdos23Certificate90H8Core.number44_Pairs4
  have bb5 : block5 Erdos23Certificate90H8Core.host44 = -316631684126709570769920000000000000 := by
    exact (blockEq5 Erdos23Certificate90H8Core.host44 tags6).trans Erdos23Certificate90H8Core.number44_Pairs5
  have bb6 : block6 Erdos23Certificate90H8Core.host44 = 0 := by
    exact (blockEq6 Erdos23Certificate90H8Core.host44 tags6).trans Erdos23Certificate90H8Core.number44_Pairs6
  have bb7 : block7 Erdos23Certificate90H8Core.host44 = 0 := by
    exact (blockEq7 Erdos23Certificate90H8Core.host44 tags6).trans Erdos23Certificate90H8Core.number44_Pairs7
  have bb8 : block8 Erdos23Certificate90H8Core.host44 = -788497595769891852472320000000000000 := by
    exact (blockEq8 Erdos23Certificate90H8Core.host44 tags6).trans Erdos23Certificate90H8Core.number44_Pairs8
  have bb9 : block9 Erdos23Certificate90H8Core.host44 = 0 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK38 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_4).symm
    exact (blockEq9 Erdos23Certificate90H8Core.host44 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams0)
  have bb10 : block10 Erdos23Certificate90H8Core.host44 = -155187087163944834799887040730603520 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK41 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_4).symm
    exact (blockEq10 Erdos23Certificate90H8Core.host44 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams1)
  have bb11 : block11 Erdos23Certificate90H8Core.host44 = 68984955652323747435186890214604800 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK44 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_2).symm
    exact (blockEq11 Erdos23Certificate90H8Core.host44 symm tags2).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams2)
  have bb12 : block12 Erdos23Certificate90H8Core.host44 = -3096368501380443233070356070973440 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK46 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_4).symm
    exact (blockEq12 Erdos23Certificate90H8Core.host44 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams3)
  have bb13 : block13 Erdos23Certificate90H8Core.host44 = -90578838934666460196258150036480000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK47 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_4).symm
    exact (blockEq13 Erdos23Certificate90H8Core.host44 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams4)
  have bb14 : block14 Erdos23Certificate90H8Core.host44 = 56874094408242213913093014724608000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK48 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_3).symm
    exact (blockEq14 Erdos23Certificate90H8Core.host44 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams5)
  have bb15 : block15 Erdos23Certificate90H8Core.host44 = -1486988891785802203537269564250398720 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK49 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_4).symm
    exact (blockEq15 Erdos23Certificate90H8Core.host44 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams6)
  have bb16 : block16 Erdos23Certificate90H8Core.host44 = -451550520122902094344420820659138560 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK50 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_4).symm
    exact (blockEq16 Erdos23Certificate90H8Core.host44 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams7)
  have bb17 : block17 Erdos23Certificate90H8Core.host44 = -204037749893066332259365267535232000 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.treeFastOK51 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_4).symm
    exact (blockEq17 Erdos23Certificate90H8Core.host44 symm tags4).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams8)
  have bb18 : block18 Erdos23Certificate90H8Core.host44 = -202399910670207415240467005893171200 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK53 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_3).symm
    exact (blockEq18 Erdos23Certificate90H8Core.host44 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams9)
  have bb19 : block19 Erdos23Certificate90H8Core.host44 = -421659939223597260623163948800409600 := by
    have hs := congrArg (fun z : ℤ => z + 0)
      (Erdos23Certificate90H8Core.symFastOK54 Erdos23Certificate90H8Core.host44 Erdos23Certificate90H8Core.tags44_3).symm
    exact (blockEq19 Erdos23Certificate90H8Core.host44 symm tags3).trans (hs.trans Erdos23Certificate90H8Core.number44_Grams10)
  have bb20 : block20 Erdos23Certificate90H8Core.host44 = 0 := by
    rw [padded, block20]
    simp only [add_zero, rawGroup6]
    rw [← rawGroup6, score6_eq_compressed]
    decide +kernel
  have bb21 : block21 Erdos23Certificate90H8Core.host44 = -1949780914191806984379578310866380800 := by
    rw [padded, block21]
    simp only [add_zero, rawGroup45]
    exact Erdos23Certificate90H8Wide7.fullHost44
  have total := (congrArg₂ Int.add bb0 (congrArg₂ Int.add bb1 (congrArg₂ Int.add bb2 (congrArg₂ Int.add bb3 (congrArg₂ Int.add bb4 (congrArg₂ Int.add bb5 (congrArg₂ Int.add bb6 (congrArg₂ Int.add bb7 (congrArg₂ Int.add bb8 (congrArg₂ Int.add bb9 (congrArg₂ Int.add bb10 (congrArg₂ Int.add bb11 (congrArg₂ Int.add bb12 (congrArg₂ Int.add bb13 (congrArg₂ Int.add bb14 (congrArg₂ Int.add bb15 (congrArg₂ Int.add bb16 (congrArg₂ Int.add bb17 (congrArg₂ Int.add bb18 (congrArg₂ Int.add bb19 (congrArg₂ Int.add bb20 (congrArg₂ Int.add bb21 (rfl : (0 : ℤ) = 0)))))))))))))))))))))))
  have actual : score Erdos23Certificate90H8Core.host44 = -263227577122302801584559903575040 :=
    (score_eq_blocks Erdos23Certificate90H8Core.host44).trans (total.trans (by decide +kernel))
  rw [← padded, actual]
  decide +kernel

end Erdos23Certificate90H8
