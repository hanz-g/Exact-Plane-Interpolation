import EPI.FiveData.Parts.G8054K0
import EPI.FiveData.Parts.G8054K1
import EPI.FiveData.Parts.G8054K2
import EPI.FiveData.Parts.G8054K3
import EPI.FiveData.Parts.G8054K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [8054]. -/
namespace EPI.Roster.Five.G8054
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass8054 : CheckedAt 8054 :=
  pass 8054 25469 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8054 K1.m8054 K2.m8054 K3.m8054 K4.m8054

theorem verified : Checked [8054] :=
  (Checked.cons pass8054 Checked.nil)

end
end EPI.Roster.Five.G8054
