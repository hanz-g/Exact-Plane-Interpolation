import EPI.OrbitData.M13D42K0
import EPI.OrbitData.M13D42K1
import EPI.OrbitData.M13D42K2
import EPI.OrbitData.M13D42K3
import EPI.OrbitData.M13D42K4
import EPI.OrbitData.M13D43K0
import EPI.OrbitData.M13D43K1
import EPI.OrbitData.M13D43K2
import EPI.OrbitData.M13D43K3
import EPI.OrbitData.M13D43K4

namespace EPI.OrbitData.M13
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff42 : planeExact (fun _ => 13) orbit 42 :=
  checked M13D42K0.verified M13D42K1.verified M13D42K2.verified M13D42K3.verified M13D42K4.verified (by decide)

theorem cutoff43 : planeExact (fun _ => 13) orbit 43 :=
  checked M13D43K0.verified M13D43K1.verified M13D43K2.verified M13D43K3.verified M13D43K4.verified (by decide)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 13) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 42) (by unfold critical;decide) cutoff42 cutoff43 d

end EPI.OrbitData.M13
