import IndependentCoreAcceptance
import Alpha12MaskChecks224

namespace Alpha12CoreCutAcceptance
open N5Reduction Erdos23Enumeration
set_option maxRecDepth 18000
set_option maxHeartbeats 0

theorem Alpha12MaskChecksaccept224 : CheckedCore 0x3449344d013e13421100 := by
  exact CheckedCore.of_relabelled_cut (code := 0xc32b18a907546) (by decide +kernel)
    Alpha12MaskChecks.checked224

theorem Alpha12MaskChecksaccept225 : CheckedCore 0x35091c47007b11da0000 := by
  exact CheckedCore.of_relabelled_cut (code := 0xc32b185a97046) (by decide +kernel)
    Alpha12MaskChecks.checked225

theorem Alpha12MaskChecksaccept226 : CheckedCore 0xdf21970b8c60380020 := by
  exact CheckedCore.of_relabelled_cut (code := 0xbca9817325046) (by decide +kernel)
    Alpha12MaskChecks.checked226

theorem Alpha12MaskChecksaccept227 : CheckedCore 0x357849a434345140014 := by
  exact CheckedCore.of_relabelled_cut (code := 0xb1c983274a056) (by decide +kernel)
    Alpha12MaskChecks.checked227

theorem Alpha12MaskChecksaccept228 : CheckedCore 0x16e319389ce20226000 := by
  exact CheckedCore.of_relabelled_cut (code := 0xb9ca801732645) (by decide +kernel)
    Alpha12MaskChecks.checked228

theorem Alpha12MaskChecksaccept229 : CheckedCore 0x1686c8c143444884aa80 := by
  exact CheckedCore.of_relabelled_cut (code := 0x32c6980ba5147) (by decide +kernel)
    Alpha12MaskChecks.checked229

theorem Alpha12MaskChecksaccept230 : CheckedCore 0x7dac0c62586b026000 := by
  exact CheckedCore.of_relabelled_cut (code := 0xbc901a4732865) (by decide +kernel)
    Alpha12MaskChecks.checked230

theorem Alpha12MaskChecksaccept231 : CheckedCore 0x198b313118805288c4a0 := by
  exact CheckedCore.of_relabelled_cut (code := 0x32cb15a904876) (by decide +kernel)
    Alpha12MaskChecks.checked231

theorem Alpha12MaskChecksaccept232 : CheckedCore 0x7ecc00f2542c8c6000 := by
  exact CheckedCore.of_relabelled_cut (code := 0xbc8960a732514) (by decide +kernel)
    Alpha12MaskChecks.checked232

theorem Alpha12MaskChecksaccept233 : CheckedCore 0x16e31a389ca28226000 := by
  exact CheckedCore.of_relabelled_cut (code := 0xb8c76a5932014) (by decide +kernel)
    Alpha12MaskChecks.checked233

theorem Alpha12MaskChecksaccept234 : CheckedCore 0xb8c344d8850a14404b := by
  exact CheckedCore.of_relabelled_cut (code := 0x2316cb495a870) (by decide +kernel)
    Alpha12MaskChecks.checked234

theorem Alpha12MaskChecksaccept235 : CheckedCore 0xb8c91713448891004b := by
  exact CheckedCore.of_relabelled_cut (code := 0x8b9a65c431027) (by decide +kernel)
    Alpha12MaskChecks.checked235

theorem Alpha12MaskChecksaccept236 : CheckedCore 0xecf83e10e011251100 := by
  exact CheckedCore.of_relabelled_cut (code := 0xacb9567431820) (by decide +kernel)
    Alpha12MaskChecks.checked236

theorem Alpha12MaskChecksaccept237 : CheckedCore 0x1d13a2150a812248c412 := by
  exact CheckedCore.of_relabelled_cut (code := 0xcb437a6918520) (by decide +kernel)
    Alpha12MaskChecks.checked237

theorem Alpha12MaskChecksaccept238 : CheckedCore 0x198b313118805228d0a0 := by
  exact CheckedCore.of_relabelled_cut (code := 0x43cb679a25081) (by decide +kernel)
    Alpha12MaskChecks.checked238

theorem Alpha12MaskChecksaccept239 : CheckedCore 0x7dcc1c225460cc6000 := by
  exact CheckedCore.of_relabelled_cut (code := 0xbc6521a943870) (by decide +kernel)
    Alpha12MaskChecks.checked239

end Alpha12CoreCutAcceptance
