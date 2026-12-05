import Erdos23ResidualD12Layer11Data

namespace Erdos23Residual25D12
open Erdos23Enumeration Erdos23Profile
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option maxErrors 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_20 : checksWordTableWindow 10 22 masks10 table11 bridge11 320 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_21 : checksWordTableWindow 10 22 masks10 table11 bridge11 336 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_22 : checksWordTableWindow 10 22 masks10 table11 bridge11 352 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_23 : checksWordTableWindow 10 22 masks10 table11 bridge11 368 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_24 : checksWordTableWindow 10 22 masks10 table11 bridge11 384 16 = true := by
  decide +kernel

end Erdos23Residual25D12
