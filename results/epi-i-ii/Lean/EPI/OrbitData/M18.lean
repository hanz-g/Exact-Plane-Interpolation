import EPI.OrbitData.M18D57K0
import EPI.OrbitData.M18D57K1
import EPI.OrbitData.M18D57K2
import EPI.OrbitData.M18D57K3
import EPI.OrbitData.M18D57K4
import EPI.OrbitData.M18D58K0
import EPI.OrbitData.M18D58K1
import EPI.OrbitData.M18D58K2
import EPI.OrbitData.M18D58K3
import EPI.OrbitData.M18D58K4

namespace EPI.OrbitData.M18
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff57 : planeExact (fun _ => 18) orbit 57 :=
  checked M18D57K0.verified M18D57K1.verified M18D57K2.verified M18D57K3.verified M18D57K4.verified (by decide)

theorem cutoff58 : planeExact (fun _ => 18) orbit 58 :=
  checked M18D58K0.verified M18D58K1.verified M18D58K2.verified M18D58K3.verified M18D58K4.verified (by decide)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 18) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 57) (by unfold critical;decide) cutoff57 cutoff58 d

end EPI.OrbitData.M18
