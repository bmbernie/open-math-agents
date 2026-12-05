import IndependentCoreTightLeafTable
import IndependentCoreTightReplay

namespace IndependentCoreTightLeaves032

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves032 : List LeafMove := [
  ⟨0x3cc1c6833, 0x108e11c10869c82e70c0, 63, 0x548cb603129a7⟩,
]

private theorem ok032 :
    verifyTightSeed ⟨27, 0x428502263, 16⟩ moves032 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked032 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x428502263, 16⟩ := tightSeedCovered_of_checked ok032

private def moves033 : List LeafMove := [
  ⟨0x16aac2955, 0xa1522c53021c34d5840, 15, 0x94876cba50132⟩,
  ⟨0x16a6c2959, 0xa2522c53021c2cd5840, 15, 0x94875cab60123⟩,
  ⟨0x166ac2995, 0xa1524c53021c34b5840, 15, 0x94865bac70123⟩,
  ⟨0x1666a4999, 0xa2524c53041a2cb5840, 14, 0x94876cba50231⟩,
]

private theorem ok033 :
    verifyTightSeed ⟨27, 0x28491404b, 16⟩ moves033 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked033 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x28491404b, 16⟩ := tightSeedCovered_of_checked ok033

private def moves034 : List LeafMove := [
]

private theorem ok034 :
    verifyTightSeed ⟨27, 0x84800ca0b, 17⟩ moves034 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked034 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x84800ca0b, 17⟩ := tightSeedCovered_of_checked ok034

private def moves035 : List LeafMove := [
  ⟨0x33c3cc3c, 0x207041a591c83989cc00, 63, 0x781320ab964c5⟩,
]

private theorem ok035 :
    verifyTightSeed ⟨27, 0x811094623, 16⟩ moves035 IndependentCoreTightLeafData.table = true := by
  decide +kernel

theorem checked035 :
    TightSeedCovered IndependentCoreTightLeafData.table ⟨27, 0x811094623, 16⟩ := tightSeedCovered_of_checked ok035


end IndependentCoreTightLeaves032
