import EPI.OrbitData.M17D54K0
import EPI.OrbitData.M17D54K1
import EPI.OrbitData.M17D54K2
import EPI.OrbitData.M17D54K3
import EPI.OrbitData.M17D54K4
import EPI.OrbitData.M17D55K0
import EPI.OrbitData.M17D55K1
import EPI.OrbitData.M17D55K2
import EPI.OrbitData.M17D55K3
import EPI.OrbitData.M17D55K4

namespace EPI.OrbitData.M17
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff54 : planeExact (fun _ => 17) orbit 54 :=
  checked M17D54K0.verified M17D54K1.verified M17D54K2.verified M17D54K3.verified M17D54K4.verified (by decide)

theorem cutoff55 : planeExact (fun _ => 17) orbit 55 :=
  checked M17D55K0.verified M17D55K1.verified M17D55K2.verified M17D55K3.verified M17D55K4.verified (by decide)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 17) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 54) (by unfold critical;decide) cutoff54 cutoff55 d

end EPI.OrbitData.M17
