import EPI.OrbitData.M24D76K0
import EPI.OrbitData.M24D76K1
import EPI.OrbitData.M24D76K2
import EPI.OrbitData.M24D76K3
import EPI.OrbitData.M24D76K4
import EPI.OrbitData.M24D77K0
import EPI.OrbitData.M24D77K1
import EPI.OrbitData.M24D77K2
import EPI.OrbitData.M24D77K3
import EPI.OrbitData.M24D77K4

namespace EPI.OrbitData.M24
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
set_option maxRecDepth 65536
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff76 : planeExact (fun _ => 24) orbit 76 :=
  checked M24D76K0.verified M24D76K1.verified M24D76K2.verified M24D76K3.verified M24D76K4.verified (by decide +kernel)

theorem cutoff77 : planeExact (fun _ => 24) orbit 77 :=
  checked M24D77K0.verified M24D77K1.verified M24D77K2.verified M24D77K3.verified M24D77K4.verified (by decide +kernel)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 24) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 76) (by unfold critical;decide) cutoff76 cutoff77 d

end EPI.OrbitData.M24
