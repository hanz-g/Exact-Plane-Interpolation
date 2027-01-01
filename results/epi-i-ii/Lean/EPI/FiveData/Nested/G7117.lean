import EPI.FiveData.Parts.G7117K0
import EPI.FiveData.Parts.G7117K1
import EPI.FiveData.Parts.G7117K2
import EPI.FiveData.Parts.G7117K3
import EPI.FiveData.Parts.G7117K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7117, 7123, 7129, 7135]. -/
namespace EPI.Roster.Five.G7117
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7117 : CheckedAt 7117 :=
  pass 7117 22506 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7117 K2.m7117 K3.m7117 K4.m7117 K0.m7117

theorem pass7123 : CheckedAt 7123 :=
  pass 7123 22525 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7123 K0.m7123 K1.m7123 K2.m7123 K3.m7123

theorem pass7129 : CheckedAt 7129 :=
  pass 7129 22544 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7129 K3.m7129 K4.m7129 K0.m7129 K1.m7129

theorem pass7135 : CheckedAt 7135 :=
  pass 7135 22563 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7135 K1.m7135 K2.m7135 K3.m7135 K4.m7135

theorem verified : Checked [7117, 7123, 7129, 7135] :=
  (Checked.cons pass7117 (Checked.cons pass7123 (Checked.cons pass7129 (Checked.cons pass7135 Checked.nil))))

end
end EPI.Roster.Five.G7117
