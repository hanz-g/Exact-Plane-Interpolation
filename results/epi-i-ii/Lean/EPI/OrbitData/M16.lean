import EPI.OrbitData.M16D51K0
import EPI.OrbitData.M16D51K1
import EPI.OrbitData.M16D51K2
import EPI.OrbitData.M16D51K3
import EPI.OrbitData.M16D51K4
import EPI.OrbitData.M16D52K0
import EPI.OrbitData.M16D52K1
import EPI.OrbitData.M16D52K2
import EPI.OrbitData.M16D52K3
import EPI.OrbitData.M16D52K4

namespace EPI.OrbitData.M16
open BiranII EPI.Orbit.FortyOne EPIShared.ActualAtSitesMatrix
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

theorem cutoff51 : planeExact (fun _ => 16) orbit 51 :=
  checked M16D51K0.verified M16D51K1.verified M16D51K2.verified M16D51K3.verified M16D51K4.verified (by decide)

theorem cutoff52 : planeExact (fun _ => 16) orbit 52 :=
  checked M16D52K0.verified M16D52K1.verified M16D52K2.verified M16D52K3.verified M16D52K4.verified (by decide)

theorem all_degrees (d : ℕ) :
    planeExact (fun _ => 16) (atIntegers (ZMod 41) integerOrbit) d :=
  adjacent (k := 51) (by unfold critical;decide) cutoff51 cutoff52 d

end EPI.OrbitData.M16
