import EPI.OrbitData.M19D61K0
import EPI.OrbitData.M19D61K1
import EPI.OrbitData.M19D61K2
import EPI.OrbitData.M19D61K3
import EPI.OrbitData.M19D61K4
import EPI.OrbitData.M19D62K0
import EPI.OrbitData.M19D62K1
import EPI.OrbitData.M19D62K2
import EPI.OrbitData.M19D62K3
import EPI.OrbitData.M19D62K4

namespace EPI.OrbitData.M19
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff61 : planeExact (fun _ => 19) orbit 61 :=
  checked M19D61K0.verified M19D61K1.verified M19D61K2.verified M19D61K3.verified M19D61K4.verified (by decide)

theorem cutoff62 : planeExact (fun _ => 19) orbit 62 :=
  checked M19D62K0.verified M19D62K1.verified M19D62K2.verified M19D62K3.verified M19D62K4.verified (by decide)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 19) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 61) (by unfold critical;decide) cutoff61 cutoff62 d

end EPI.OrbitData.M19
