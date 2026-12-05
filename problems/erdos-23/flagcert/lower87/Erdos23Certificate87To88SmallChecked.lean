import Erdos23Certificate87To88SmallHost000
import Erdos23Certificate87To88SmallHost001
import Erdos23Certificate87To88SmallHost002
import Erdos23Certificate87To88SmallHost003
import Erdos23Certificate87To88SmallHost004
import Erdos23Certificate87To88SmallHost005
import Erdos23Certificate87To88SmallHost006
import Erdos23Certificate87To88SmallHost007
import Erdos23Certificate87To88SmallHost008
import Erdos23Certificate87To88SmallHost009
import Erdos23Certificate87To88SmallHost010
import Erdos23Certificate87To88SmallHost011
import Erdos23Certificate87To88SmallHost012
import Erdos23Certificate87To88SmallHost013
import Erdos23Certificate87To88SmallHost014
import Erdos23Certificate87To88SmallHost015
import Erdos23Certificate87To88SmallHost016
import Erdos23Certificate87To88SmallHost017
import Erdos23Certificate87To88SmallHost018
import Erdos23Certificate87To88SmallHost019
import Erdos23Certificate87To88SmallHost020
import Erdos23Certificate87To88SmallHost021
import Erdos23Certificate87To88SmallHost022
import Erdos23Certificate87To88SmallHost023
import Erdos23Certificate87To88SmallHost024
import Erdos23Certificate87To88SmallHost025
import Erdos23Certificate87To88SmallHost026
import Erdos23Certificate87To88SmallHost027
import Erdos23Certificate87To88SmallHost028
import Erdos23Certificate87To88SmallHost029
import Erdos23Certificate87To88SmallHost030
import Erdos23Certificate87To88SmallHost031
import Erdos23Certificate87To88SmallHost032
import Erdos23Certificate87To88SmallHost033
import Erdos23Certificate87To88SmallHost034
import Erdos23Certificate87To88SmallHost035
import Erdos23Certificate87To88SmallHost036
import Erdos23Certificate87To88SmallHost037
import Erdos23Certificate87To88SmallHost038
import Erdos23Certificate87To88SmallHost039
import Erdos23Certificate87To88SmallHost040
import Erdos23Certificate87To88SmallHost041
import Erdos23Certificate87To88SmallHost042
import Erdos23Certificate87To88SmallHost043
import Erdos23Certificate87To88SmallHost044
import Erdos23Certificate87To88SmallHost045
import Erdos23Certificate87To88SmallHost046
import Erdos23Certificate87To88SmallHost047
import Erdos23Certificate87To88SmallHost048
import Erdos23Certificate87To88SmallHost049
import Erdos23Certificate87To88SmallHost050
import Erdos23Certificate87To88SmallHost051
import Erdos23Certificate87To88SmallHost052
import Erdos23Certificate87To88SmallHost053
import Erdos23Certificate87To88SmallHost054
import Erdos23Certificate87To88SmallHost055
import Erdos23Certificate87To88SmallHost056
import Erdos23Certificate87To88SmallHost057
import Erdos23Certificate87To88SmallHost058
import Erdos23Certificate87To88SmallHost059
import Erdos23Certificate87To88SmallHost060
import Erdos23Certificate87To88SmallHost061
import Erdos23Certificate87To88SmallHost062
import Erdos23Certificate87To88SmallHost063
import Erdos23Certificate87To88SmallHost064
import Erdos23Certificate87To88SmallHost065
import Erdos23Certificate87To88SmallHost066
import Erdos23Certificate87To88SmallHost067
import Erdos23Certificate87To88SmallHost068
import Erdos23Certificate87To88SmallHost069
import Erdos23Certificate87To88SmallHost070
import Erdos23Certificate87To88SmallHost071
import Erdos23Certificate87To88SmallHost072
import Erdos23Certificate87To88SmallHost073
import Erdos23Certificate87To88SmallHost074
import Erdos23Certificate87To88SmallHost075
import Erdos23Certificate87To88SmallHost076
import Erdos23Certificate87To88SmallHost077
import Erdos23Certificate87To88SmallHost078
import Erdos23Certificate87To88SmallHost079
import Erdos23Certificate87To88SmallHost080
import Erdos23Certificate87To88SmallHost081
import Erdos23Certificate87To88SmallHost082
import Erdos23Certificate87To88SmallHost083
import Erdos23Certificate87To88SmallHost084
import Erdos23Certificate87To88SmallHost085
import Erdos23Certificate87To88SmallHost086
import Erdos23Certificate87To88SmallHost087
import Erdos23Certificate87To88SmallHost088
import Erdos23Certificate87To88SmallHost089
import Erdos23Certificate87To88SmallHost090
import Erdos23Certificate87To88SmallHost091
import Erdos23Certificate87To88SmallHost092
import Erdos23Certificate87To88SmallHost093
import Erdos23Certificate87To88SmallHost094
import Erdos23Certificate87To88SmallHost095
import Erdos23Certificate87To88SmallHost096
import Erdos23Certificate87To88SmallHost097
import Erdos23Certificate87To88SmallHost098
import Erdos23Certificate87To88SmallHost099
import Erdos23Certificate87To88SmallHost100
import Erdos23Certificate87To88SmallHost101
import Erdos23Certificate87To88SmallHost102
import Erdos23Certificate87To88SmallHost103
import Erdos23Certificate87To88SmallHost104
import Erdos23Certificate87To88SmallHost105
import Erdos23Certificate87To88SmallHost106
import Erdos23Certificate87To88SmallValues

namespace Erdos23Certificate87To88.Small
open Erdos23Enumeration
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem smallValuesCorrect (i : Fin FlagHosts7.masks7.size) :
    smallValues[i.val]?.getD 0 = smallScore FlagHosts7.masks7[i.val] := by
  by_cases index0 : i.val = 0
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x0 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index0).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (0 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index0).trans rfl
    rw [host, value]; exact smallValue0.symm
  by_cases index1 : i.val = 1
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index1).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (0 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index1).trans rfl
    rw [host, value]; exact smallValue1.symm
  by_cases index2 : i.val = 2
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x21 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index2).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (0 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index2).trans rfl
    rw [host, value]; exact smallValue2.symm
  by_cases index3 : i.val = 3
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x4021 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index3).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (0 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index3).trans rfl
    rw [host, value]; exact smallValue3.symm
  by_cases index4 : i.val = 4
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0xc021 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index4).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-12514752963661784351500800 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index4).trans rfl
    rw [host, value]; exact smallValue4.symm
  by_cases index5 : i.val = 5
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x61 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index5).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (5988549308093608345353600 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index5).trans rfl
    rw [host, value]; exact smallValue5.symm
  by_cases index6 : i.val = 6
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x461 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index6).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (13657836496392112296074400 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index6).trans rfl
    rw [host, value]; exact smallValue6.symm
  by_cases index7 : i.val = 7
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x8461 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index7).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (12813250378703919508517760 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index7).trans rfl
    rw [host, value]; exact smallValue7.symm
  by_cases index8 : i.val = 8
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x10461 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index8).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (5068374598009010722622400 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index8).trans rfl
    rw [host, value]; exact smallValue8.symm
  by_cases index9 : i.val = 9
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x20461 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index9).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (16110517263182223782135760 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index9).trans rfl
    rw [host, value]; exact smallValue9.symm
  by_cases index10 : i.val = 10
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x861 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index10).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (7951052745522794146766400 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index10).trans rfl
    rw [host, value]; exact smallValue10.symm
  by_cases index11 : i.val = 11
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x20861 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index11).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (5627231924728465161189600 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index11).trans rfl
    rw [host, value]; exact smallValue11.symm
  by_cases index12 : i.val = 12
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x80861 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index12).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-9204499549232436078942720 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index12).trans rfl
    rw [host, value]; exact smallValue12.symm
  by_cases index13 : i.val = 13
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1061 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index13).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (10451974018793729665279200 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index13).trans rfl
    rw [host, value]; exact smallValue13.symm
  by_cases index14 : i.val = 14
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index14).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (21775626873097247942841600 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index14).trans rfl
    rw [host, value]; exact smallValue14.symm
  by_cases index15 : i.val = 15
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0xb :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index15).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (51812747182682910171681840 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index15).trans rfl
    rw [host, value]; exact smallValue15.symm
  by_cases index16 : i.val = 16
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x4b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index16).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (76388796441739719546687360 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index16).trans rfl
    rw [host, value]; exact smallValue16.symm
  by_cases index17 : i.val = 17
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x44b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index17).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (70340731096853870095968000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index17).trans rfl
    rw [host, value]; exact smallValue17.symm
  by_cases index18 : i.val = 18
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x844b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index18).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (0 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index18).trans rfl
    rw [host, value]; exact smallValue18.symm
  by_cases index19 : i.val = 19
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1044b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index19).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-8863555486495433535060480 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index19).trans rfl
    rw [host, value]; exact smallValue19.symm
  by_cases index20 : i.val = 20
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x84b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index20).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (7478561872190674346934240 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index20).trans rfl
    rw [host, value]; exact smallValue20.symm
  by_cases index21 : i.val = 21
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1084b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index21).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-26145386981723405768183280 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index21).trans rfl
    rw [host, value]; exact smallValue21.symm
  by_cases index22 : i.val = 22
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x2084b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index22).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-1175574721590629937651840 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index22).trans rfl
    rw [host, value]; exact smallValue22.symm
  by_cases index23 : i.val = 23
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x10084b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index23).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-10814214971363981070296160 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index23).trans rfl
    rw [host, value]; exact smallValue23.symm
  by_cases index24 : i.val = 24
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x8b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index24).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (9308710655663022450870000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index24).trans rfl
    rw [host, value]; exact smallValue24.symm
  by_cases index25 : i.val = 25
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x88b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index25).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-8680608659183656367296800 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index25).trans rfl
    rw [host, value]; exact smallValue25.symm
  by_cases index26 : i.val = 26
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x2088b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index26).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-10782666994785691407561360 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index26).trans rfl
    rw [host, value]; exact smallValue26.symm
  by_cases index27 : i.val = 27
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x108b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index27).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-1648976537518552927004640 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index27).trans rfl
    rw [host, value]; exact smallValue27.symm
  by_cases index28 : i.val = 28
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x4108b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index28).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (2093072813235317757778560 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index28).trans rfl
    rw [host, value]; exact smallValue28.symm
  by_cases index29 : i.val = 29
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x8108b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index29).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-265570114655165825942160 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index29).trans rfl
    rw [host, value]; exact smallValue29.symm
  by_cases index30 : i.val = 30
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x408b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index30).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-7616502950809110419181120 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index30).trans rfl
    rw [host, value]; exact smallValue30.symm
  by_cases index31 : i.val = 31
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x8408b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index31).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-19405137581433809489406720 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index31).trans rfl
    rw [host, value]; exact smallValue31.symm
  by_cases index32 : i.val = 32
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x10408b :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index32).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (7523203132138784534231280 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index32).trans rfl
    rw [host, value]; exact smallValue32.symm
  by_cases index33 : i.val = 33
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x13 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index33).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (9812626190312208334840800 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index33).trans rfl
    rw [host, value]; exact smallValue33.symm
  by_cases index34 : i.val = 34
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x113 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index34).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-1184495611431660796088160 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index34).trans rfl
    rw [host, value]; exact smallValue34.symm
  by_cases index35 : i.val = 35
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x2113 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index35).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (6996607228419480196733760 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index35).trans rfl
    rw [host, value]; exact smallValue35.symm
  by_cases index36 : i.val = 36
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x82113 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index36).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (2113136114562487483918560 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index36).trans rfl
    rw [host, value]; exact smallValue36.symm
  by_cases index37 : i.val = 37
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x182113 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index37).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (24107058297333244047360000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index37).trans rfl
    rw [host, value]; exact smallValue37.symm
  by_cases index38 : i.val = 38
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x6113 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index38).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (2851828772491242638311680 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index38).trans rfl
    rw [host, value]; exact smallValue38.symm
  by_cases index39 : i.val = 39
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0xe113 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index39).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (13668833179164421199364000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index39).trans rfl
    rw [host, value]; exact smallValue39.symm
  by_cases index40 : i.val = 40
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x36113 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index40).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (15434371574031485749123680 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index40).trans rfl
    rw [host, value]; exact smallValue40.symm
  by_cases index41 : i.val = 41
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x66113 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index41).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (199586666195714276340480 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index41).trans rfl
    rw [host, value]; exact smallValue41.symm
  by_cases index42 : i.val = 42
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x313 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index42).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (4444226787236013123840000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index42).trans rfl
    rw [host, value]; exact smallValue42.symm
  by_cases index43 : i.val = 43
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x100313 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index43).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-40895834460000000000000000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index43).trans rfl
    rw [host, value]; exact smallValue43.symm
  by_cases index44 : i.val = 44
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x713 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index44).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-382109805029243765550720 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index44).trans rfl
    rw [host, value]; exact smallValue44.symm
  by_cases index45 : i.val = 45
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x8713 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index45).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (3483312008765309565473760 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index45).trans rfl
    rw [host, value]; exact smallValue45.symm
  by_cases index46 : i.val = 46
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x10713 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index46).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (4160271991422502591011360 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index46).trans rfl
    rw [host, value]; exact smallValue46.symm
  by_cases index47 : i.val = 47
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x40713 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index47).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (7159540478197622176748640 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index47).trans rfl
    rw [host, value]; exact smallValue47.symm
  by_cases index48 : i.val = 48
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x100713 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index48).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-14636996035987893531492480 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index48).trans rfl
    rw [host, value]; exact smallValue48.symm
  by_cases index49 : i.val = 49
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x110713 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index49).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-4045452462934485203681280 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index49).trans rfl
    rw [host, value]; exact smallValue49.symm
  by_cases index50 : i.val = 50
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1b13 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index50).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-39542483957681223159840 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index50).trans rfl
    rw [host, value]; exact smallValue50.symm
  by_cases index51 : i.val = 51
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x9b13 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index51).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (337454428560619086201600 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index51).trans rfl
    rw [host, value]; exact smallValue51.symm
  by_cases index52 : i.val = 52
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x11b13 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index52).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (2822706248478013342578240 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index52).trans rfl
    rw [host, value]; exact smallValue52.symm
  by_cases index53 : i.val = 53
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x31b13 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index53).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-14142604174068053559255840 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index53).trans rfl
    rw [host, value]; exact smallValue53.symm
  by_cases index54 : i.val = 54
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x41b13 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index54).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (11582926272762758163203520 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index54).trans rfl
    rw [host, value]; exact smallValue54.symm
  by_cases index55 : i.val = 55
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x49b13 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index55).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-119684872115911439362560 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index55).trans rfl
    rw [host, value]; exact smallValue55.symm
  by_cases index56 : i.val = 56
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x61b13 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index56).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (11891631393536934502982400 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index56).trans rfl
    rw [host, value]; exact smallValue56.symm
  by_cases index57 : i.val = 57
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x109b13 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index57).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-19252597358443661562689280 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index57).trans rfl
    rw [host, value]; exact smallValue57.symm
  by_cases index58 : i.val = 58
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x33 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index58).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (11831238234897099680059200 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index58).trans rfl
    rw [host, value]; exact smallValue58.symm
  by_cases index59 : i.val = 59
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x4033 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index59).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (14268919666524032346480000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index59).trans rfl
    rw [host, value]; exact smallValue59.symm
  by_cases index60 : i.val = 60
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0xc033 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index60).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-11208675529454010333610080 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index60).trans rfl
    rw [host, value]; exact smallValue60.symm
  by_cases index61 : i.val = 61
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x84033 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index61).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-32613037608283602048000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index61).trans rfl
    rw [host, value]; exact smallValue61.symm
  by_cases index62 : i.val = 62
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x73 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index62).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-2768732591704222225693680 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index62).trans rfl
    rw [host, value]; exact smallValue62.symm
  by_cases index63 : i.val = 63
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x473 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index63).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-11194895068106171672254320 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index63).trans rfl
    rw [host, value]; exact smallValue63.symm
  by_cases index64 : i.val = 64
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x8473 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index64).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-12766958445742549058725200 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index64).trans rfl
    rw [host, value]; exact smallValue64.symm
  by_cases index65 : i.val = 65
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x10473 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index65).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-3535767645141398413364160 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index65).trans rfl
    rw [host, value]; exact smallValue65.symm
  by_cases index66 : i.val = 66
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x40473 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index66).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-35262422500885235871860160 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index66).trans rfl
    rw [host, value]; exact smallValue66.symm
  by_cases index67 : i.val = 67
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x80473 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index67).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-6059594397402514259840880 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index67).trans rfl
    rw [host, value]; exact smallValue67.symm
  by_cases index68 : i.val = 68
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x180473 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index68).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-24843388717888739461743360 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index68).trans rfl
    rw [host, value]; exact smallValue68.symm
  by_cases index69 : i.val = 69
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x873 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index69).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-3269137679574694668978720 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index69).trans rfl
    rw [host, value]; exact smallValue69.symm
  by_cases index70 : i.val = 70
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x20873 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index70).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-885861059941548610649760 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index70).trans rfl
    rw [host, value]; exact smallValue70.symm
  by_cases index71 : i.val = 71
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x80873 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index71).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-1851157970777127591830880 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index71).trans rfl
    rw [host, value]; exact smallValue71.symm
  by_cases index72 : i.val = 72
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x2073 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index72).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-25048334769015371585063520 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index72).trans rfl
    rw [host, value]; exact smallValue72.symm
  by_cases index73 : i.val = 73
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x82073 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index73).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-10847825993246444589532560 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index73).trans rfl
    rw [host, value]; exact smallValue73.symm
  by_cases index74 : i.val = 74
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x4073 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index74).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (2987714360515633188973200 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index74).trans rfl
    rw [host, value]; exact smallValue74.symm
  by_cases index75 : i.val = 75
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x84073 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index75).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-11277375379225990058486400 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index75).trans rfl
    rw [host, value]; exact smallValue75.symm
  by_cases index76 : i.val = 76
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x104073 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index76).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-6351049581969517792510080 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index76).trans rfl
    rw [host, value]; exact smallValue76.symm
  by_cases index77 : i.val = 77
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x4873 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index77).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (6276784096193463409608000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index77).trans rfl
    rw [host, value]; exact smallValue77.symm
  by_cases index78 : i.val = 78
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0xc873 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index78).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (4757793107094936794376480 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index78).trans rfl
    rw [host, value]; exact smallValue78.symm
  by_cases index79 : i.val = 79
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x24873 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index79).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-254209610443101618120480 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index79).trans rfl
    rw [host, value]; exact smallValue79.symm
  by_cases index80 : i.val = 80
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x34873 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index80).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-19384250799539905881962880 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index80).trans rfl
    rw [host, value]; exact smallValue80.symm
  by_cases index81 : i.val = 81
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0xa4873 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index81).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (11897759458379245565266560 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index81).trans rfl
    rw [host, value]; exact smallValue81.symm
  by_cases index82 : i.val = 82
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index82).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (1315804954494034898043840 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index82).trans rfl
    rw [host, value]; exact smallValue82.symm
  by_cases index83 : i.val = 83
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1001b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index83).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-55911184610406279988968000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index83).trans rfl
    rw [host, value]; exact smallValue83.symm
  by_cases index84 : i.val = 84
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x5b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index84).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (9757191967958822563438080 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index84).trans rfl
    rw [host, value]; exact smallValue84.symm
  by_cases index85 : i.val = 85
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x85b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index85).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (10877704340414893960600320 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index85).trans rfl
    rw [host, value]; exact smallValue85.symm
  by_cases index86 : i.val = 86
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x105b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index86).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (10020027171185506339849440 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index86).trans rfl
    rw [host, value]; exact smallValue86.symm
  by_cases index87 : i.val = 87
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x405b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index87).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (17591054044930120590962400 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index87).trans rfl
    rw [host, value]; exact smallValue87.symm
  by_cases index88 : i.val = 88
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1005b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index88).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-23914945468361151349800480 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index88).trans rfl
    rw [host, value]; exact smallValue88.symm
  by_cases index89 : i.val = 89
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x9b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index89).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-19030875254859311011866240 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index89).trans rfl
    rw [host, value]; exact smallValue89.symm
  by_cases index90 : i.val = 90
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x109b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index90).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-19839901961662867320128640 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index90).trans rfl
    rw [host, value]; exact smallValue90.symm
  by_cases index91 : i.val = 91
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x209b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index91).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-33261452045031308684937120 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index91).trans rfl
    rw [host, value]; exact smallValue91.symm
  by_cases index92 : i.val = 92
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1009b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index92).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-40224185194743261152634960 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index92).trans rfl
    rw [host, value]; exact smallValue92.symm
  by_cases index93 : i.val = 93
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x19b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index93).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (1308276542567219491791360 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index93).trans rfl
    rw [host, value]; exact smallValue93.symm
  by_cases index94 : i.val = 94
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x99b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index94).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (7999659324341597477341440 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index94).trans rfl
    rw [host, value]; exact smallValue94.symm
  by_cases index95 : i.val = 95
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x119b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index95).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (3601484794536091460683200 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index95).trans rfl
    rw [host, value]; exact smallValue95.symm
  by_cases index96 : i.val = 96
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x319b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index96).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (69129491800320000000000000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index96).trans rfl
    rw [host, value]; exact smallValue96.symm
  by_cases index97 : i.val = 97
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x499b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index97).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-16024954862485314428832000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index97).trans rfl
    rw [host, value]; exact smallValue97.symm
  by_cases index98 : i.val = 98
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x25b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index98).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (32789590956700641097252800 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index98).trans rfl
    rw [host, value]; exact smallValue98.symm
  by_cases index99 : i.val = 99
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0xa5b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index99).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (24528583831298211882045120 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index99).trans rfl
    rw [host, value]; exact smallValue99.symm
  by_cases index100 : i.val = 100
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x825b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index100).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (1687502952940040226846720 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index100).trans rfl
    rw [host, value]; exact smallValue100.symm
  by_cases index101 : i.val = 101
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x8a5b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index101).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-25073165383279027410400800 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index101).trans rfl
    rw [host, value]; exact smallValue101.symm
  by_cases index102 : i.val = 102
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x1825b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index102).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-45016925586744629662905600 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index102).trans rfl
    rw [host, value]; exact smallValue102.symm
  by_cases index103 : i.val = 103
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x65b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index103).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (77127934902797839428000000 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index103).trans rfl
    rw [host, value]; exact smallValue103.symm
  by_cases index104 : i.val = 104
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0xe5b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index104).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (25219211936038120897763040 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index104).trans rfl
    rw [host, value]; exact smallValue104.symm
  by_cases index105 : i.val = 105
  · have host : FlagHosts7.masks7[i.val]?.getD 0 = 0x365b3 :=
      (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index105).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
    have value : smallValues[i.val]?.getD 0 = (-91142226566506992409459200 : ℤ) :=
      (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index105).trans rfl
    rw [host, value]; exact smallValue105.symm
  have index106 : i.val = 106 := by
    have bound : i.val < 107 := i.isLt
    omega
  have host : FlagHosts7.masks7[i.val]?.getD 0 = 0xce5b3 :=
    (congrArg (fun j : ℕ => FlagHosts7.masks7[j]?.getD 0) index106).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at host
  have value : smallValues[i.val]?.getD 0 = (-290343865561344000000000000 : ℤ) :=
    (congrArg (fun j : ℕ => smallValues[j]?.getD 0) index106).trans rfl
  rw [host, value]; exact smallValue106.symm

end Erdos23Certificate87To88.Small
