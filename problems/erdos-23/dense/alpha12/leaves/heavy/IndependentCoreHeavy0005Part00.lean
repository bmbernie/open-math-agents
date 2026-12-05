import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0005

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves006 : List LeafMove := [
  ⟨0x7e38e07edc, 0x701dc0e3878f038000, 523, 0x6b43a5987c210⟩,
  ⟨0x7e38e07ecd, 0x341dc0e3878f038000, 3740, 0x6b3a095487c21⟩,
  ⟨0x7e38e07ecb, 0x2c1dc0e3878f038000, 4309, 0x6b3a8754910c2⟩,
  ⟨0x7e38e07ec7, 0x1c1dc0e3878f038000, 7001, 0x6ba10543987c2⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 56, 7, 59]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 56, 7, 59] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e38e07e5e, 0x781cc0e3878f038000, 192, 0x643acb9587210⟩,
  ⟨0x7e38e07e5b, 0x6c1cc0e3878f038000, 4687, 0x43609875bca12⟩,
  ⟨0x7e38e07e4f, 0x3c1cc0e3878f038000, 288, 0x63ca54b987021⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 56, 7, 57]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 56, 7, 57] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e38e07e1f, 0x7c1c40e3878f038000, 9424, 0xc643a5879b210⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 56, 7, 56]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 56, 7, 56] :=
  nodeCovered_of_slice ok008

private def moves009 : List LeafMove := [
  ⟨0x7e38e077f8, 0xe00fc0e3878f038000, 9424, 0xb643a5879c210⟩,
  ⟨0x7e38e077e9, 0xa40fc0e3878f038000, 2478, 0x6b3a504879c21⟩,
  ⟨0x7e38e077e3, 0x8c0fc0e3878f038000, 7195, 0x6ba10598743c2⟩,
  ⟨0x7e38e077d9, 0x640fc0e3878f038000, 9673, 0xb643a8790c521⟩,
  ⟨0x7e38e077cb, 0x2c0fc0e3878f038000, 4516, 0x63ba109874c25⟩,
  ⟨0x7e38e077c7, 0x1c0fc0e3878f038000, 3039, 0xb6987210a435c⟩,
]

private theorem ok009 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 56, 7, 31]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 56, 7, 31] :=
  nodeCovered_of_slice ok009

private def moves010 : List LeafMove := [
  ⟨0x7e38e076fc, 0xf00dc0e3878f038000, 192, 0x643abc9587102⟩,
  ⟨0x7e38e076f9, 0xe40dc0e3878f038000, 4687, 0x43609875cba12⟩,
  ⟨0x7e38e076ed, 0xb40dc0e3878f038000, 255, 0x63acb95487021⟩,
  ⟨0x7e38e076eb, 0xac0dc0e3878f038000, 2057, 0x365410cb879a2⟩,
  ⟨0x7e38e076e7, 0x9c0dc0e3878f038000, 115, 0x65b439ac10872⟩,
  ⟨0x7e38e076dd, 0x740dc0e3878f038000, 673, 0x643acb9870521⟩,
  ⟨0x7e38e076db, 0x6c0dc0e3878f038000, 4444, 0x436acb1087952⟩,
  ⟨0x7e38e076cf, 0x3c0dc0e3878f038000, 2679, 0x63ca987b41052⟩,
]

private theorem ok010 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 56, 7, 27]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 56, 7, 27] :=
  nodeCovered_of_slice ok010

private def moves011 : List LeafMove := [
  ⟨0x7e38e0767e, 0xf80cc0e3878f038000, 523, 0x6c43a5987b021⟩,
  ⟨0x7e38e0766f, 0xbc0cc0e3878f038000, 2478, 0x6c3a405879b21⟩,
  ⟨0x7e38e0765f, 0x7c0cc0e3878f038000, 9673, 0xc643a8790b521⟩,
]

private theorem ok011 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 56, 7, 25]
      moves011 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node011 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 56, 7, 25] :=
  nodeCovered_of_slice ok011

private def moves012 : List LeafMove := [
  ⟨0x7e38e073f9, 0xe407c0e3878f038000, 288, 0x63ba54c987021⟩,
  ⟨0x7e38e073f3, 0xcc07c0e3878f038000, 115, 0x63c549ab10872⟩,
  ⟨0x7e38e073db, 0x6c07c0e3878f038000, 2679, 0x63ba987c41052⟩,
  ⟨0x7e38e073d7, 0x5c07c0e3878f038000, 993, 0x6cb43a9210875⟩,
  ⟨0x7e38e073cf, 0x3c07c0e3878f038000, 10557, 0x36879a210cb54⟩,
]

private theorem ok012 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 56, 7, 15]
      moves012 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node012 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 56, 7, 15] :=
  nodeCovered_of_slice ok012

private def moves013 : List LeafMove := [
  ⟨0x7e38e072fd, 0xf405c0e3878f038000, 3740, 0x6c3a095487b12⟩,
  ⟨0x7e38e072fb, 0xec05c0e3878f038000, 4309, 0x6c3a8754910b2⟩,
  ⟨0x7e38e072f7, 0xdc05c0e3878f038000, 7195, 0x6ca10398754b2⟩,
  ⟨0x7e38e072df, 0x7c05c0e3878f038000, 4516, 0x63ca109874b25⟩,
]

private theorem ok013 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 56, 7, 11]
      moves013 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node013 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 56, 7, 11] :=
  nodeCovered_of_slice ok013

private def moves014 : List LeafMove := [
  ⟨0x7e38e071fb, 0xec03c0e3878f038000, 7001, 0x6ca10543987b2⟩,
  ⟨0x7e38e071df, 0x7c03c0e3878f038000, 3039, 0xc6987210a435b⟩,
]

private theorem ok014 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 56, 7, 7]
      moves014 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node014 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 56, 7, 7] :=
  nodeCovered_of_slice ok014

private def moves017 : List LeafMove := [
  ⟨0x7e38666fa9, 0xa41f44c1978f038000, 512, 0x6b53a9487c021⟩,
  ⟨0x7e38666fa6, 0x981f44c1978f038000, 4310, 0x6b5a8743921c0⟩,
  ⟨0x7e38666fa3, 0x8c1f44c1978f038000, 2376, 0x6b59a14387c02⟩,
  ⟨0x7e38666f99, 0x641f44c1978f038000, 510, 0x6b43a9587c021⟩,
  ⟨0x7e38666f8e, 0x381f44c1978f038000, 2675, 0x6b3a4875921c0⟩,
  ⟨0x7e38666f8b, 0x2c1f44c1978f038000, 2378, 0x6b39a15487c02⟩,
  ⟨0x7e38666f87, 0x1c1f44c1978f038000, 6999, 0x6b921543a87c0⟩,
]

private theorem ok017 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 62]
      moves017 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node017 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 62] :=
  nodeCovered_of_slice ok017

private def moves018 : List LeafMove := [
  ⟨0x7e38666eec, 0xb01dc4c1978f038000, 513, 0x6b53a9487c210⟩,
  ⟨0x7e38666ee6, 0x981dc4c1978f038000, 2379, 0x6b5a914387c20⟩,
  ⟨0x7e38666ee5, 0x941dc4c1978f038000, 3741, 0x6b5a094387c21⟩,
  ⟨0x7e38666ee3, 0x8c1dc4c1978f038000, 9081, 0xb659a438710c2⟩,
  ⟨0x7e38666edc, 0x701dc4c1978f038000, 511, 0x6b43a9587c210⟩,
  ⟨0x7e38666ece, 0x381dc4c1978f038000, 2377, 0x6b3a914587c20⟩,
  ⟨0x7e38666ecd, 0x341dc4c1978f038000, 3739, 0x6b3a095487c21⟩,
  ⟨0x7e38666ecb, 0x2c1dc4c1978f038000, 9082, 0xb639a548710c2⟩,
  ⟨0x7e38666ec7, 0x1c1dc4c1978f038000, 7000, 0x6ba01435987c2⟩,
]

private theorem ok018 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 59]
      moves018 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node018 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 59] :=
  nodeCovered_of_slice ok018

private def moves019 : List LeafMove := [
  ⟨0x7e38666eae, 0xb81d44c1978f038000, 2056, 0x53619487bca20⟩,
  ⟨0x7e38666ead, 0xb41d44c1978f038000, 193, 0x635ac9b487102⟩,
  ⟨0x7e38666eab, 0xac1d44c1978f038000, 2044, 0x35641ab87c902⟩,
  ⟨0x7e38666ea7, 0x9c1d44c1978f038000, 312, 0x65c9ab4387120⟩,
  ⟨0x7e38666e9e, 0x781d44c1978f038000, 4134, 0x43619587bca20⟩,
  ⟨0x7e38666e9d, 0x741d44c1978f038000, 229, 0x643ca9b587120⟩,
  ⟨0x7e38666e9b, 0x6c1d44c1978f038000, 2583, 0x436a1b587c902⟩,
  ⟨0x7e38666e8f, 0x3c1d44c1978f038000, 311, 0x63ca9b4587102⟩,
]

private theorem ok019 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 58]
      moves019 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node019 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 58] :=
  nodeCovered_of_slice ok019

private def moves020 : List LeafMove := [
  ⟨0x7e38666e6e, 0xb81cc4c1978f038000, 194, 0x635acb9487021⟩,
  ⟨0x7e38666e6b, 0xac1cc4c1978f038000, 2052, 0x53609487bac12⟩,
  ⟨0x7e38666e67, 0x9c1cc4c1978f038000, 329, 0x65ca43b987021⟩,
  ⟨0x7e38666e5e, 0x781cc4c1978f038000, 228, 0x643ca9b587021⟩,
  ⟨0x7e38666e5b, 0x6c1cc4c1978f038000, 6489, 0x436905b87ac12⟩,
  ⟨0x7e38666e4f, 0x3c1cc4c1978f038000, 289, 0x63ca45b987021⟩,
]

private theorem ok020 :
    verifySharpSliceList 6 7 0x203 26 23 1 [7, 56, 56, 25, 38, 57]
      moves020 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node020 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1 [7, 56, 56, 25, 38, 57] :=
  nodeCovered_of_slice ok020

end IndependentCoreHeavy0005
