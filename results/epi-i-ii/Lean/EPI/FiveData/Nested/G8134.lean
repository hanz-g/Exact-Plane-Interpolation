import EPI.FiveData.Parts.G8134K0
import EPI.FiveData.Parts.G8134K1
import EPI.FiveData.Parts.G8134K2
import EPI.FiveData.Parts.G8134K3
import EPI.FiveData.Parts.G8134K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [8134, 8140, 8146, 8152, 8158]. -/
namespace EPI.Roster.Five.G8134
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass8134 : CheckedAt 8134 :=
  pass 8134 25722 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m8134 K4.m8134 K0.m8134 K1.m8134 K2.m8134

theorem pass8140 : CheckedAt 8140 :=
  pass 8140 25741 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m8140 K2.m8140 K3.m8140 K4.m8140 K0.m8140

theorem pass8146 : CheckedAt 8146 :=
  pass 8146 25760 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m8146 K0.m8146 K1.m8146 K2.m8146 K3.m8146

theorem pass8152 : CheckedAt 8152 :=
  pass 8152 25779 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m8152 K3.m8152 K4.m8152 K0.m8152 K1.m8152

theorem pass8158 : CheckedAt 8158 :=
  pass 8158 25798 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8158 K1.m8158 K2.m8158 K3.m8158 K4.m8158

theorem verified : Checked [8134, 8140, 8146, 8152, 8158] :=
  (Checked.cons pass8134 (Checked.cons pass8140 (Checked.cons pass8146 (Checked.cons pass8152 (Checked.cons pass8158 Checked.nil)))))

end
end EPI.Roster.Five.G8134
