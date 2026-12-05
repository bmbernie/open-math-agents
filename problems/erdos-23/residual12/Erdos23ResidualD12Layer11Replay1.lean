import Erdos23ResidualD12Layer11Data

namespace Erdos23Residual25D12
open Erdos23Enumeration Erdos23Profile
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option maxErrors 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_0 : checksWordTableWindow 10 22 masks10 table11 bridge11 0 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_1 : checksWordTableWindow 10 22 masks10 table11 bridge11 16 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_2 : checksWordTableWindow 10 22 masks10 table11 bridge11 32 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_3 : checksWordTableWindow 10 22 masks10 table11 bridge11 48 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_4 : checksWordTableWindow 10 22 masks10 table11 bridge11 64 16 = true := by
  decide +kernel

end Erdos23Residual25D12
