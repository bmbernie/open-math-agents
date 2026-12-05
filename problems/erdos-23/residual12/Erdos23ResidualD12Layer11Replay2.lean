import Erdos23ResidualD12Layer11Data

namespace Erdos23Residual25D12
open Erdos23Enumeration Erdos23Profile
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option maxErrors 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_5 : checksWordTableWindow 10 22 masks10 table11 bridge11 80 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_6 : checksWordTableWindow 10 22 masks10 table11 bridge11 96 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_7 : checksWordTableWindow 10 22 masks10 table11 bridge11 112 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_8 : checksWordTableWindow 10 22 masks10 table11 bridge11 128 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_9 : checksWordTableWindow 10 22 masks10 table11 bridge11 144 16 = true := by
  decide +kernel

end Erdos23Residual25D12
