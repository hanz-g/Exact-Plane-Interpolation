import EPI.FiveData.Parts.G8091K0
import EPI.FiveData.Parts.G8091K1
import EPI.FiveData.Parts.G8091K2
import EPI.FiveData.Parts.G8091K3
import EPI.FiveData.Parts.G8091K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [8091, 8097, 8103, 8109]. -/
namespace EPI.Roster.Five.G8091
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass8091 : CheckedAt 8091 :=
  pass 8091 25586 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m8091 K2.m8091 K3.m8091 K4.m8091 K0.m8091

theorem pass8097 : CheckedAt 8097 :=
  pass 8097 25605 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m8097 K0.m8097 K1.m8097 K2.m8097 K3.m8097

theorem pass8103 : CheckedAt 8103 :=
  pass 8103 25624 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m8103 K3.m8103 K4.m8103 K0.m8103 K1.m8103

theorem pass8109 : CheckedAt 8109 :=
  pass 8109 25643 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8109 K1.m8109 K2.m8109 K3.m8109 K4.m8109

theorem verified : Checked [8091, 8097, 8103, 8109] :=
  (Checked.cons pass8091 (Checked.cons pass8097 (Checked.cons pass8103 (Checked.cons pass8109 Checked.nil))))

end
end EPI.Roster.Five.G8091
