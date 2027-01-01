import EPI.FiveData.Parts.G8115K0
import EPI.FiveData.Parts.G8115K1
import EPI.FiveData.Parts.G8115K2
import EPI.FiveData.Parts.G8115K3
import EPI.FiveData.Parts.G8115K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [8115, 8121]. -/
namespace EPI.Roster.Five.G8115
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass8115 : CheckedAt 8115 :=
  pass 8115 25662 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m8115 K3.m8115 K4.m8115 K0.m8115 K1.m8115

theorem pass8121 : CheckedAt 8121 :=
  pass 8121 25681 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8121 K1.m8121 K2.m8121 K3.m8121 K4.m8121

theorem verified : Checked [8115, 8121] :=
  (Checked.cons pass8115 (Checked.cons pass8121 Checked.nil))

end
end EPI.Roster.Five.G8115
