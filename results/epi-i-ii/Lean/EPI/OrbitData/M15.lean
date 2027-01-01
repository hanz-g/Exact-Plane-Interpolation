import EPI.OrbitData.M15D48K0
import EPI.OrbitData.M15D48K1
import EPI.OrbitData.M15D48K2
import EPI.OrbitData.M15D48K3
import EPI.OrbitData.M15D48K4
import EPI.OrbitData.M15D49K0
import EPI.OrbitData.M15D49K1
import EPI.OrbitData.M15D49K2
import EPI.OrbitData.M15D49K3
import EPI.OrbitData.M15D49K4

namespace EPI.OrbitData.M15
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff48 : planeExact (fun _ => 15) orbit 48 :=
  checked M15D48K0.verified M15D48K1.verified M15D48K2.verified M15D48K3.verified M15D48K4.verified (by decide)

theorem cutoff49 : planeExact (fun _ => 15) orbit 49 :=
  checked M15D49K0.verified M15D49K1.verified M15D49K2.verified M15D49K3.verified M15D49K4.verified (by decide)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 15) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 48) (by unfold critical;decide) cutoff48 cutoff49 d

end EPI.OrbitData.M15
