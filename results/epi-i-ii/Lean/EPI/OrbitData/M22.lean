import EPI.OrbitData.M22D70K0
import EPI.OrbitData.M22D70K1
import EPI.OrbitData.M22D70K2
import EPI.OrbitData.M22D70K3
import EPI.OrbitData.M22D70K4
import EPI.OrbitData.M22D71K0
import EPI.OrbitData.M22D71K1
import EPI.OrbitData.M22D71K2
import EPI.OrbitData.M22D71K3
import EPI.OrbitData.M22D71K4

namespace EPI.OrbitData.M22
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
set_option maxRecDepth 65536
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff70 : planeExact (fun _ => 22) orbit 70 :=
  checked M22D70K0.verified M22D70K1.verified M22D70K2.verified M22D70K3.verified M22D70K4.verified (by decide +kernel)

theorem cutoff71 : planeExact (fun _ => 22) orbit 71 :=
  checked M22D71K0.verified M22D71K1.verified M22D71K2.verified M22D71K3.verified M22D71K4.verified (by decide +kernel)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 22) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 70) (by unfold critical;decide) cutoff70 cutoff71 d

end EPI.OrbitData.M22
