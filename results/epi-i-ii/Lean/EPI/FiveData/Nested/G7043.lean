import EPI.FiveData.Parts.G7043K0
import EPI.FiveData.Parts.G7043K1
import EPI.FiveData.Parts.G7043K2
import EPI.FiveData.Parts.G7043K3
import EPI.FiveData.Parts.G7043K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7043, 7049, 7055, 7061]. -/
namespace EPI.Roster.Five.G7043
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7043 : CheckedAt 7043 :=
  pass 7043 22272 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7043 K2.m7043 K3.m7043 K4.m7043 K0.m7043

theorem pass7049 : CheckedAt 7049 :=
  pass 7049 22291 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7049 K0.m7049 K1.m7049 K2.m7049 K3.m7049

theorem pass7055 : CheckedAt 7055 :=
  pass 7055 22310 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7055 K3.m7055 K4.m7055 K0.m7055 K1.m7055

theorem pass7061 : CheckedAt 7061 :=
  pass 7061 22329 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7061 K1.m7061 K2.m7061 K3.m7061 K4.m7061

theorem verified : Checked [7043, 7049, 7055, 7061] :=
  (Checked.cons pass7043 (Checked.cons pass7049 (Checked.cons pass7055 (Checked.cons pass7061 Checked.nil))))

end
end EPI.Roster.Five.G7043
