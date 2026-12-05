import Erdos23ResidualD12Layer11Data

namespace Erdos23Residual25D12
open Erdos23Enumeration Erdos23Profile
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option maxErrors 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_10 : checksWordTableWindow 10 22 masks10 table11 bridge11 160 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_11 : checksWordTableWindow 10 22 masks10 table11 bridge11 176 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_12 : checksWordTableWindow 10 22 masks10 table11 bridge11 192 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_13 : checksWordTableWindow 10 22 masks10 table11 bridge11 208 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_14 : checksWordTableWindow 10 22 masks10 table11 bridge11 224 16 = true := by
  decide +kernel

end Erdos23Residual25D12
