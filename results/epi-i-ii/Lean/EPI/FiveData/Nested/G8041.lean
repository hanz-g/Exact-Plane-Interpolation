import EPI.FiveData.Parts.G8041K0
import EPI.FiveData.Parts.G8041K1
import EPI.FiveData.Parts.G8041K2
import EPI.FiveData.Parts.G8041K3
import EPI.FiveData.Parts.G8041K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [8041, 8047]. -/
namespace EPI.Roster.Five.G8041
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass8041 : CheckedAt 8041 :=
  pass 8041 25428 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m8041 K3.m8041 K4.m8041 K0.m8041 K1.m8041

theorem pass8047 : CheckedAt 8047 :=
  pass 8047 25447 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8047 K1.m8047 K2.m8047 K3.m8047 K4.m8047

theorem verified : Checked [8041, 8047] :=
  (Checked.cons pass8041 (Checked.cons pass8047 Checked.nil))

end
end EPI.Roster.Five.G8041
