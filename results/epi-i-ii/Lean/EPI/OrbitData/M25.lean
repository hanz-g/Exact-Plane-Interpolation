import EPI.OrbitData.M25D80K0
import EPI.OrbitData.M25D80K1
import EPI.OrbitData.M25D80K2
import EPI.OrbitData.M25D80K3
import EPI.OrbitData.M25D80K4
import EPI.OrbitData.M25D81K0
import EPI.OrbitData.M25D81K1
import EPI.OrbitData.M25D81K2
import EPI.OrbitData.M25D81K3
import EPI.OrbitData.M25D81K4

namespace EPI.OrbitData.M25
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
set_option maxRecDepth 65536
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff80 : planeExact (fun _ => 25) orbit 80 :=
  checked M25D80K0.verified M25D80K1.verified M25D80K2.verified M25D80K3.verified M25D80K4.verified (by decide +kernel)

theorem cutoff81 : planeExact (fun _ => 25) orbit 81 :=
  checked M25D81K0.verified M25D81K1.verified M25D81K2.verified M25D81K3.verified M25D81K4.verified (by decide +kernel)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 25) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 80) (by unfold critical;decide) cutoff80 cutoff81 d

end EPI.OrbitData.M25
