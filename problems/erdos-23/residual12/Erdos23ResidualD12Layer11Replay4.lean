import Erdos23ResidualD12Layer11Data

namespace Erdos23Residual25D12
open Erdos23Enumeration Erdos23Profile
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option maxErrors 8

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_15 : checksWordTableWindow 10 22 masks10 table11 bridge11 240 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_16 : checksWordTableWindow 10 22 masks10 table11 bridge11 256 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_17 : checksWordTableWindow 10 22 masks10 table11 bridge11 272 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_18 : checksWordTableWindow 10 22 masks10 table11 bridge11 288 16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem checked11_19 : checksWordTableWindow 10 22 masks10 table11 bridge11 304 16 = true := by
  decide +kernel

end Erdos23Residual25D12
