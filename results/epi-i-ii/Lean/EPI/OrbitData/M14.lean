import EPI.OrbitData.M14D45K0
import EPI.OrbitData.M14D45K1
import EPI.OrbitData.M14D45K2
import EPI.OrbitData.M14D45K3
import EPI.OrbitData.M14D45K4
import EPI.OrbitData.M14D46K0
import EPI.OrbitData.M14D46K1
import EPI.OrbitData.M14D46K2
import EPI.OrbitData.M14D46K3
import EPI.OrbitData.M14D46K4

namespace EPI.OrbitData.M14
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff45 : planeExact (fun _ => 14) orbit 45 :=
  checked M14D45K0.verified M14D45K1.verified M14D45K2.verified M14D45K3.verified M14D45K4.verified (by decide)

theorem cutoff46 : planeExact (fun _ => 14) orbit 46 :=
  checked M14D46K0.verified M14D46K1.verified M14D46K2.verified M14D46K3.verified M14D46K4.verified (by decide)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 14) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 45) (by unfold critical;decide) cutoff45 cutoff46 d

end EPI.OrbitData.M14
