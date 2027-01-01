import EPI.OrbitData.M21D67K0
import EPI.OrbitData.M21D67K1
import EPI.OrbitData.M21D67K2
import EPI.OrbitData.M21D67K3
import EPI.OrbitData.M21D67K4
import EPI.OrbitData.M21D68K0
import EPI.OrbitData.M21D68K1
import EPI.OrbitData.M21D68K2
import EPI.OrbitData.M21D68K3
import EPI.OrbitData.M21D68K4

namespace EPI.OrbitData.M21
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff67 : planeExact (fun _ => 21) orbit 67 :=
  checked M21D67K0.verified M21D67K1.verified M21D67K2.verified M21D67K3.verified M21D67K4.verified (by decide)

theorem cutoff68 : planeExact (fun _ => 21) orbit 68 :=
  checked M21D68K0.verified M21D68K1.verified M21D68K2.verified M21D68K3.verified M21D68K4.verified (by decide)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 21) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 67) (by unfold critical;decide) cutoff67 cutoff68 d

end EPI.OrbitData.M21
