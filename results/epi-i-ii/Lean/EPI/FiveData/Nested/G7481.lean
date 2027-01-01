import EPI.FiveData.Parts.G7481K0
import EPI.FiveData.Parts.G7481K1
import EPI.FiveData.Parts.G7481K2
import EPI.FiveData.Parts.G7481K3
import EPI.FiveData.Parts.G7481K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7481]. -/
namespace EPI.Roster.Five.G7481
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7481 : CheckedAt 7481 :=
  pass 7481 23657 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7481 K1.m7481 K2.m7481 K3.m7481 K4.m7481

theorem verified : Checked [7481] :=
  (Checked.cons pass7481 Checked.nil)

end
end EPI.Roster.Five.G7481
