import EPI.FiveData.Parts.G7179K0
import EPI.FiveData.Parts.G7179K1
import EPI.FiveData.Parts.G7179K2
import EPI.FiveData.Parts.G7179K3
import EPI.FiveData.Parts.G7179K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7179, 7185]. -/
namespace EPI.Roster.Five.G7179
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7179 : CheckedAt 7179 :=
  pass 7179 22702 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7179 K3.m7179 K4.m7179 K0.m7179 K1.m7179

theorem pass7185 : CheckedAt 7185 :=
  pass 7185 22721 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7185 K1.m7185 K2.m7185 K3.m7185 K4.m7185

theorem verified : Checked [7179, 7185] :=
  (Checked.cons pass7179 (Checked.cons pass7185 Checked.nil))

end
end EPI.Roster.Five.G7179
