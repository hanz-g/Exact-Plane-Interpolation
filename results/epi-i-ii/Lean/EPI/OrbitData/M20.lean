import EPI.OrbitData.M20D64K0
import EPI.OrbitData.M20D64K1
import EPI.OrbitData.M20D64K2
import EPI.OrbitData.M20D64K3
import EPI.OrbitData.M20D64K4
import EPI.OrbitData.M20D65K0
import EPI.OrbitData.M20D65K1
import EPI.OrbitData.M20D65K2
import EPI.OrbitData.M20D65K3
import EPI.OrbitData.M20D65K4

namespace EPI.OrbitData.M20
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff64 : planeExact (fun _ => 20) orbit 64 :=
  checked M20D64K0.verified M20D64K1.verified M20D64K2.verified M20D64K3.verified M20D64K4.verified (by decide)

theorem cutoff65 : planeExact (fun _ => 20) orbit 65 :=
  checked M20D65K0.verified M20D65K1.verified M20D65K2.verified M20D65K3.verified M20D65K4.verified (by decide)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 20) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 64) (by unfold critical;decide) cutoff64 cutoff65 d

end EPI.OrbitData.M20
