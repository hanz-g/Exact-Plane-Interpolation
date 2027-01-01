import EPI.FiveData.Parts.G7690K0
import EPI.FiveData.Parts.G7690K1
import EPI.FiveData.Parts.G7690K2
import EPI.FiveData.Parts.G7690K3
import EPI.FiveData.Parts.G7690K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7690, 7696, 7702]. -/
namespace EPI.Roster.Five.G7690
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7690 : CheckedAt 7690 :=
  pass 7690 24318 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7690 K0.m7690 K1.m7690 K2.m7690 K3.m7690

theorem pass7696 : CheckedAt 7696 :=
  pass 7696 24337 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7696 K3.m7696 K4.m7696 K0.m7696 K1.m7696

theorem pass7702 : CheckedAt 7702 :=
  pass 7702 24356 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7702 K1.m7702 K2.m7702 K3.m7702 K4.m7702

theorem verified : Checked [7690, 7696, 7702] :=
  (Checked.cons pass7690 (Checked.cons pass7696 (Checked.cons pass7702 Checked.nil)))

end
end EPI.Roster.Five.G7690
