import EPI.OrbitData.M23D73K0
import EPI.OrbitData.M23D73K1
import EPI.OrbitData.M23D73K2
import EPI.OrbitData.M23D73K3
import EPI.OrbitData.M23D73K4
import EPI.OrbitData.M23D74K0
import EPI.OrbitData.M23D74K1
import EPI.OrbitData.M23D74K2
import EPI.OrbitData.M23D74K3
import EPI.OrbitData.M23D74K4

namespace EPI.OrbitData.M23
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
set_option maxRecDepth 65536
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff73 : planeExact (fun _ => 23) orbit 73 :=
  checked M23D73K0.verified M23D73K1.verified M23D73K2.verified M23D73K3.verified M23D73K4.verified (by decide +kernel)

theorem cutoff74 : planeExact (fun _ => 23) orbit 74 :=
  checked M23D74K0.verified M23D74K1.verified M23D74K2.verified M23D74K3.verified M23D74K4.verified (by decide +kernel)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 23) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 73) (by unfold critical;decide) cutoff73 cutoff74 d

end EPI.OrbitData.M23
