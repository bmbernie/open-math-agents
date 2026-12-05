import Erdos23Certificate85To86CountedIndexedHost0
import Erdos23Certificate85To86CountedIndexedHost1
import Erdos23Certificate85To86CountedIndexedHost2
import Erdos23Certificate85To86CountedIndexedHost3
import Erdos23Certificate85To86CountedIndexedHost4
import Erdos23Certificate85To86CountedIndexedHost5
import Erdos23Certificate85To86CountedIndexedHost6
import Erdos23Certificate85To86CountedIndexedHost7
import Erdos23Certificate85To86CountedIndexedHost8
import Erdos23Certificate85To86CountedIndexedHost9
import Erdos23Certificate85To86CountedIndexedHost10
import Erdos23Certificate85To86CountedIndexedHost11
import Erdos23Certificate85To86CountedIndexedHost12
import Erdos23Certificate85To86CountedIndexedHost13
import Erdos23Certificate85To86CountedIndexedHost14
import Erdos23Certificate85To86CountedIndexedHost15
import Erdos23Certificate85To86CountedIndexedHost16
import Erdos23Certificate85To86CountedIndexedHost17
import Erdos23Certificate85To86CountedIndexedHost18
import Erdos23Certificate85To86CountedIndexedHost19
import Erdos23Certificate85To86CountedIndexedHost20
import Erdos23Certificate85To86CountedIndexedHost21
import Erdos23Certificate85To86CountedIndexedHost22
import Erdos23Certificate85To86CountedIndexedHost23
import Erdos23Certificate85To86CountedIndexedHost24
import Erdos23Certificate85To86CountedIndexedHost25
import Erdos23Certificate85To86CountedIndexedHost26
import Erdos23Certificate85To86CountedIndexedHost27
import Erdos23Certificate85To86CountedIndexedHost28
import Erdos23Certificate85To86CountedIndexedHost29
import Erdos23Certificate85To86CountedIndexedHost30
import Erdos23Certificate85To86CountedIndexedHost31
import Erdos23Certificate85To86CountedIndexedHost32
import Erdos23Certificate85To86CountedIndexedHost33
import Erdos23Certificate85To86CountedIndexedHost34
import Erdos23Certificate85To86CountedIndexedHost35
import Erdos23Certificate85To86CountedIndexedHost36
import Erdos23Certificate85To86CountedIndexedHost37
import Erdos23Certificate85To86CountedIndexedHost38
import Erdos23Certificate85To86CountedIndexedHost39
import Erdos23Certificate85To86CountedIndexedHost40
import Erdos23Certificate85To86CountedIndexedHost41
import Erdos23Certificate85To86CountedIndexedHost42
import Erdos23Certificate85To86CountedIndexedHost43
import Erdos23Certificate85To86CountedIndexedHost44
import Erdos23Certificate85To86CountedIndexedHost45
import Erdos23Certificate85To86CountedIndexedHost46
import Erdos23Certificate85To86CountedIndexedHost47
import Erdos23Certificate85To86CountedIndexedHost48
import Erdos23Certificate85To86CountedIndexedHost49
import Erdos23Certificate85To86CountedIndexedHost50
import Erdos23Certificate85To86CountedIndexedHost51
import Erdos23Certificate85To86CountedIndexedHost52
import Erdos23Certificate85To86CountedIndexedHost53
import Erdos23Certificate85To86CountedIndexedHost54
import Erdos23Certificate85To86CountedIndexedHost55
import Erdos23Certificate85To86CountedIndexedHost56
import Erdos23Certificate85To86CountedIndexedHost57
import Erdos23Certificate85To86CountedIndexedHost58
import Erdos23Certificate85To86CountedIndexedHost59
import Erdos23Certificate85To86CountedIndexedHost60
import Erdos23Certificate85To86CountedIndexedHost61
import Erdos23Certificate85To86CountedIndexedHost62
import Erdos23Certificate85To86CountedIndexedHost63
import Erdos23Certificate85To86CountedIndexedHost64
import Erdos23Certificate85To86CountedIndexedHost65
import Erdos23Certificate85To86CountedIndexedHost66
import Erdos23Certificate85To86CountedIndexedHost67
import Erdos23Certificate85To86CountedIndexedHost68
import Erdos23Certificate85To86CountedIndexedHost69
import Erdos23Certificate85To86CountedIndexedHost70
import Erdos23Certificate85To86CountedIndexedHost71
import Erdos23Certificate85To86CountedIndexedHost72
import Erdos23Certificate85To86CountedIndexedHost73
import Erdos23Certificate85To86CountedIndexedHost74
import Erdos23Certificate85To86CountedIndexedHost75
import Erdos23Certificate85To86CountedIndexedHost76
import Erdos23Certificate85To86CountedIndexedHost77
import Erdos23Certificate85To86CountedIndexedHost78
import Erdos23Certificate85To86CountedIndexedHost79
import Erdos23Certificate85To86CountedIndexedHost80
import Erdos23Certificate85To86CountedIndexedHost81
import Erdos23Certificate85To86CountedIndexedHost82
import Erdos23Certificate85To86CountedIndexedHost83
import Erdos23Certificate85To86CountedIndexedHost84
import Erdos23Certificate85To86CountedIndexedHost85
import Erdos23Certificate85To86CountedIndexedHost86
import Erdos23Certificate85To86CountedIndexedHost87
import Erdos23Certificate85To86CountedIndexedHost88
import Erdos23Certificate85To86CountedIndexedHost89
import Erdos23Certificate85To86CountedIndexedHost90
import Erdos23Certificate85To86CountedIndexedHost91
import Erdos23Certificate85To86CountedIndexedHost92
import Erdos23Certificate85To86CountedIndexedHost93
import Erdos23Certificate85To86CountedIndexedHost94
import Erdos23Certificate85To86CountedIndexedHost95
import Erdos23Certificate85To86CountedIndexedHost96
import Erdos23Certificate85To86CountedIndexedHost97
import Erdos23Certificate85To86CountedIndexedHost98
import Erdos23Certificate85To86CountedIndexedHost99
import Erdos23Certificate85To86CountedIndexedHost100
import Erdos23Certificate85To86CountedIndexedHost101
import Erdos23Certificate85To86CountedIndexedHost102
import Erdos23Certificate85To86CountedIndexedHost103
import Erdos23Certificate85To86CountedIndexedHost104
import Erdos23Certificate85To86CountedIndexedHost105
import Erdos23Certificate85To86CountedIndexedHost106
import FlagHosts7

namespace Erdos23Certificate85To86Counted
open Erdos23Enumeration FlagHosts7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem checked (i : Fin masks7.size) : compactScore masks7[i.val] < 0 := by
  have hi : i.val < 107 := i.isLt
  by_cases h0 : i.val = 0
  · have hw : masks7[i.val]?.getD 0 = 0x0 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h0).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked0
  by_cases h1 : i.val = 1
  · have hw : masks7[i.val]?.getD 0 = 0x1 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h1).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked1
  by_cases h2 : i.val = 2
  · have hw : masks7[i.val]?.getD 0 = 0x21 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h2).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked2
  by_cases h3 : i.val = 3
  · have hw : masks7[i.val]?.getD 0 = 0x4021 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h3).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked3
  by_cases h4 : i.val = 4
  · have hw : masks7[i.val]?.getD 0 = 0xc021 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h4).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked4
  by_cases h5 : i.val = 5
  · have hw : masks7[i.val]?.getD 0 = 0x61 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h5).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked5
  by_cases h6 : i.val = 6
  · have hw : masks7[i.val]?.getD 0 = 0x461 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h6).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked6
  by_cases h7 : i.val = 7
  · have hw : masks7[i.val]?.getD 0 = 0x8461 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h7).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked7
  by_cases h8 : i.val = 8
  · have hw : masks7[i.val]?.getD 0 = 0x10461 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h8).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked8
  by_cases h9 : i.val = 9
  · have hw : masks7[i.val]?.getD 0 = 0x20461 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h9).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked9
  by_cases h10 : i.val = 10
  · have hw : masks7[i.val]?.getD 0 = 0x861 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h10).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked10
  by_cases h11 : i.val = 11
  · have hw : masks7[i.val]?.getD 0 = 0x20861 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h11).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked11
  by_cases h12 : i.val = 12
  · have hw : masks7[i.val]?.getD 0 = 0x80861 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h12).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked12
  by_cases h13 : i.val = 13
  · have hw : masks7[i.val]?.getD 0 = 0x1061 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h13).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked13
  by_cases h14 : i.val = 14
  · have hw : masks7[i.val]?.getD 0 = 0x3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h14).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked14
  by_cases h15 : i.val = 15
  · have hw : masks7[i.val]?.getD 0 = 0xb :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h15).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked15
  by_cases h16 : i.val = 16
  · have hw : masks7[i.val]?.getD 0 = 0x4b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h16).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked16
  by_cases h17 : i.val = 17
  · have hw : masks7[i.val]?.getD 0 = 0x44b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h17).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked17
  by_cases h18 : i.val = 18
  · have hw : masks7[i.val]?.getD 0 = 0x844b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h18).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked18
  by_cases h19 : i.val = 19
  · have hw : masks7[i.val]?.getD 0 = 0x1044b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h19).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked19
  by_cases h20 : i.val = 20
  · have hw : masks7[i.val]?.getD 0 = 0x84b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h20).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked20
  by_cases h21 : i.val = 21
  · have hw : masks7[i.val]?.getD 0 = 0x1084b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h21).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked21
  by_cases h22 : i.val = 22
  · have hw : masks7[i.val]?.getD 0 = 0x2084b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h22).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked22
  by_cases h23 : i.val = 23
  · have hw : masks7[i.val]?.getD 0 = 0x10084b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h23).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked23
  by_cases h24 : i.val = 24
  · have hw : masks7[i.val]?.getD 0 = 0x8b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h24).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked24
  by_cases h25 : i.val = 25
  · have hw : masks7[i.val]?.getD 0 = 0x88b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h25).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked25
  by_cases h26 : i.val = 26
  · have hw : masks7[i.val]?.getD 0 = 0x2088b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h26).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked26
  by_cases h27 : i.val = 27
  · have hw : masks7[i.val]?.getD 0 = 0x108b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h27).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked27
  by_cases h28 : i.val = 28
  · have hw : masks7[i.val]?.getD 0 = 0x4108b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h28).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked28
  by_cases h29 : i.val = 29
  · have hw : masks7[i.val]?.getD 0 = 0x8108b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h29).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked29
  by_cases h30 : i.val = 30
  · have hw : masks7[i.val]?.getD 0 = 0x408b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h30).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked30
  by_cases h31 : i.val = 31
  · have hw : masks7[i.val]?.getD 0 = 0x8408b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h31).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked31
  by_cases h32 : i.val = 32
  · have hw : masks7[i.val]?.getD 0 = 0x10408b :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h32).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked32
  by_cases h33 : i.val = 33
  · have hw : masks7[i.val]?.getD 0 = 0x13 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h33).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked33
  by_cases h34 : i.val = 34
  · have hw : masks7[i.val]?.getD 0 = 0x113 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h34).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked34
  by_cases h35 : i.val = 35
  · have hw : masks7[i.val]?.getD 0 = 0x2113 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h35).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked35
  by_cases h36 : i.val = 36
  · have hw : masks7[i.val]?.getD 0 = 0x82113 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h36).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked36
  by_cases h37 : i.val = 37
  · have hw : masks7[i.val]?.getD 0 = 0x182113 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h37).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked37
  by_cases h38 : i.val = 38
  · have hw : masks7[i.val]?.getD 0 = 0x6113 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h38).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked38
  by_cases h39 : i.val = 39
  · have hw : masks7[i.val]?.getD 0 = 0xe113 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h39).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked39
  by_cases h40 : i.val = 40
  · have hw : masks7[i.val]?.getD 0 = 0x36113 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h40).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked40
  by_cases h41 : i.val = 41
  · have hw : masks7[i.val]?.getD 0 = 0x66113 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h41).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked41
  by_cases h42 : i.val = 42
  · have hw : masks7[i.val]?.getD 0 = 0x313 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h42).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked42
  by_cases h43 : i.val = 43
  · have hw : masks7[i.val]?.getD 0 = 0x100313 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h43).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked43
  by_cases h44 : i.val = 44
  · have hw : masks7[i.val]?.getD 0 = 0x713 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h44).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked44
  by_cases h45 : i.val = 45
  · have hw : masks7[i.val]?.getD 0 = 0x8713 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h45).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked45
  by_cases h46 : i.val = 46
  · have hw : masks7[i.val]?.getD 0 = 0x10713 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h46).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked46
  by_cases h47 : i.val = 47
  · have hw : masks7[i.val]?.getD 0 = 0x40713 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h47).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked47
  by_cases h48 : i.val = 48
  · have hw : masks7[i.val]?.getD 0 = 0x100713 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h48).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked48
  by_cases h49 : i.val = 49
  · have hw : masks7[i.val]?.getD 0 = 0x110713 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h49).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked49
  by_cases h50 : i.val = 50
  · have hw : masks7[i.val]?.getD 0 = 0x1b13 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h50).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked50
  by_cases h51 : i.val = 51
  · have hw : masks7[i.val]?.getD 0 = 0x9b13 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h51).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked51
  by_cases h52 : i.val = 52
  · have hw : masks7[i.val]?.getD 0 = 0x11b13 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h52).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked52
  by_cases h53 : i.val = 53
  · have hw : masks7[i.val]?.getD 0 = 0x31b13 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h53).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked53
  by_cases h54 : i.val = 54
  · have hw : masks7[i.val]?.getD 0 = 0x41b13 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h54).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked54
  by_cases h55 : i.val = 55
  · have hw : masks7[i.val]?.getD 0 = 0x49b13 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h55).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked55
  by_cases h56 : i.val = 56
  · have hw : masks7[i.val]?.getD 0 = 0x61b13 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h56).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked56
  by_cases h57 : i.val = 57
  · have hw : masks7[i.val]?.getD 0 = 0x109b13 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h57).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked57
  by_cases h58 : i.val = 58
  · have hw : masks7[i.val]?.getD 0 = 0x33 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h58).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked58
  by_cases h59 : i.val = 59
  · have hw : masks7[i.val]?.getD 0 = 0x4033 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h59).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked59
  by_cases h60 : i.val = 60
  · have hw : masks7[i.val]?.getD 0 = 0xc033 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h60).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked60
  by_cases h61 : i.val = 61
  · have hw : masks7[i.val]?.getD 0 = 0x84033 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h61).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked61
  by_cases h62 : i.val = 62
  · have hw : masks7[i.val]?.getD 0 = 0x73 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h62).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked62
  by_cases h63 : i.val = 63
  · have hw : masks7[i.val]?.getD 0 = 0x473 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h63).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked63
  by_cases h64 : i.val = 64
  · have hw : masks7[i.val]?.getD 0 = 0x8473 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h64).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked64
  by_cases h65 : i.val = 65
  · have hw : masks7[i.val]?.getD 0 = 0x10473 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h65).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked65
  by_cases h66 : i.val = 66
  · have hw : masks7[i.val]?.getD 0 = 0x40473 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h66).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked66
  by_cases h67 : i.val = 67
  · have hw : masks7[i.val]?.getD 0 = 0x80473 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h67).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked67
  by_cases h68 : i.val = 68
  · have hw : masks7[i.val]?.getD 0 = 0x180473 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h68).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked68
  by_cases h69 : i.val = 69
  · have hw : masks7[i.val]?.getD 0 = 0x873 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h69).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked69
  by_cases h70 : i.val = 70
  · have hw : masks7[i.val]?.getD 0 = 0x20873 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h70).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked70
  by_cases h71 : i.val = 71
  · have hw : masks7[i.val]?.getD 0 = 0x80873 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h71).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked71
  by_cases h72 : i.val = 72
  · have hw : masks7[i.val]?.getD 0 = 0x2073 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h72).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked72
  by_cases h73 : i.val = 73
  · have hw : masks7[i.val]?.getD 0 = 0x82073 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h73).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked73
  by_cases h74 : i.val = 74
  · have hw : masks7[i.val]?.getD 0 = 0x4073 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h74).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked74
  by_cases h75 : i.val = 75
  · have hw : masks7[i.val]?.getD 0 = 0x84073 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h75).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked75
  by_cases h76 : i.val = 76
  · have hw : masks7[i.val]?.getD 0 = 0x104073 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h76).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked76
  by_cases h77 : i.val = 77
  · have hw : masks7[i.val]?.getD 0 = 0x4873 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h77).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked77
  by_cases h78 : i.val = 78
  · have hw : masks7[i.val]?.getD 0 = 0xc873 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h78).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked78
  by_cases h79 : i.val = 79
  · have hw : masks7[i.val]?.getD 0 = 0x24873 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h79).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked79
  by_cases h80 : i.val = 80
  · have hw : masks7[i.val]?.getD 0 = 0x34873 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h80).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked80
  by_cases h81 : i.val = 81
  · have hw : masks7[i.val]?.getD 0 = 0xa4873 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h81).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked81
  by_cases h82 : i.val = 82
  · have hw : masks7[i.val]?.getD 0 = 0x1b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h82).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked82
  by_cases h83 : i.val = 83
  · have hw : masks7[i.val]?.getD 0 = 0x1001b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h83).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked83
  by_cases h84 : i.val = 84
  · have hw : masks7[i.val]?.getD 0 = 0x5b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h84).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked84
  by_cases h85 : i.val = 85
  · have hw : masks7[i.val]?.getD 0 = 0x85b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h85).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked85
  by_cases h86 : i.val = 86
  · have hw : masks7[i.val]?.getD 0 = 0x105b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h86).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked86
  by_cases h87 : i.val = 87
  · have hw : masks7[i.val]?.getD 0 = 0x405b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h87).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked87
  by_cases h88 : i.val = 88
  · have hw : masks7[i.val]?.getD 0 = 0x1005b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h88).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked88
  by_cases h89 : i.val = 89
  · have hw : masks7[i.val]?.getD 0 = 0x9b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h89).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked89
  by_cases h90 : i.val = 90
  · have hw : masks7[i.val]?.getD 0 = 0x109b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h90).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked90
  by_cases h91 : i.val = 91
  · have hw : masks7[i.val]?.getD 0 = 0x209b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h91).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked91
  by_cases h92 : i.val = 92
  · have hw : masks7[i.val]?.getD 0 = 0x1009b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h92).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked92
  by_cases h93 : i.val = 93
  · have hw : masks7[i.val]?.getD 0 = 0x19b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h93).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked93
  by_cases h94 : i.val = 94
  · have hw : masks7[i.val]?.getD 0 = 0x99b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h94).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked94
  by_cases h95 : i.val = 95
  · have hw : masks7[i.val]?.getD 0 = 0x119b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h95).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked95
  by_cases h96 : i.val = 96
  · have hw : masks7[i.val]?.getD 0 = 0x319b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h96).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked96
  by_cases h97 : i.val = 97
  · have hw : masks7[i.val]?.getD 0 = 0x499b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h97).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked97
  by_cases h98 : i.val = 98
  · have hw : masks7[i.val]?.getD 0 = 0x25b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h98).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked98
  by_cases h99 : i.val = 99
  · have hw : masks7[i.val]?.getD 0 = 0xa5b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h99).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked99
  by_cases h100 : i.val = 100
  · have hw : masks7[i.val]?.getD 0 = 0x825b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h100).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked100
  by_cases h101 : i.val = 101
  · have hw : masks7[i.val]?.getD 0 = 0x8a5b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h101).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked101
  by_cases h102 : i.val = 102
  · have hw : masks7[i.val]?.getD 0 = 0x1825b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h102).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked102
  by_cases h103 : i.val = 103
  · have hw : masks7[i.val]?.getD 0 = 0x65b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h103).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked103
  by_cases h104 : i.val = 104
  · have hw : masks7[i.val]?.getD 0 = 0xe5b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h104).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked104
  by_cases h105 : i.val = 105
  · have hw : masks7[i.val]?.getD 0 = 0x365b3 :=
      (congrArg (fun j : ℕ => masks7[j]?.getD 0) h105).trans rfl
    simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
    rw [hw]
    exact checked105
  have hlast : i.val = 106 := by omega
  have hw : masks7[i.val]?.getD 0 = 0xce5b3 :=
    (congrArg (fun j : ℕ => masks7[j]?.getD 0) hlast).trans rfl
  simp only [Array.getElem?_eq_getElem i.isLt, Option.getD_some] at hw
  rw [hw]
  exact checked106

theorem eliminates {A : AdjMatrix 25} (bad : CutObstruction 25 85 86 A) : False := by
  apply certificate_eliminates_obstruction (by decide : 7 ≤ 25) covered7
    ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)) _ bad
  intro word hw
  rw [← compactScore_eq]
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hw)
  exact checked ⟨i, hi⟩

end Erdos23Certificate85To86Counted

#print axioms Erdos23Certificate85To86Counted.eliminates


