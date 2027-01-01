import EPI.FiveData.Parts.G8128K0
import EPI.FiveData.Parts.G8128K1
import EPI.FiveData.Parts.G8128K2
import EPI.FiveData.Parts.G8128K3
import EPI.FiveData.Parts.G8128K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [8128]. -/
namespace EPI.Roster.Five.G8128
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass8128 : CheckedAt 8128 :=
  pass 8128 25703 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8128 K1.m8128 K2.m8128 K3.m8128 K4.m8128

theorem verified : Checked [8128] :=
  (Checked.cons pass8128 Checked.nil)

end
end EPI.Roster.Five.G8128
