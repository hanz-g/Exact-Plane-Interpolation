import EPI.FiveData.Parts.G7031K0
import EPI.FiveData.Parts.G7031K1
import EPI.FiveData.Parts.G7031K2
import EPI.FiveData.Parts.G7031K3
import EPI.FiveData.Parts.G7031K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7031, 7037]. -/
namespace EPI.Roster.Five.G7031
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7031 : CheckedAt 7031 :=
  pass 7031 22234 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7031 K3.m7031 K4.m7031 K0.m7031 K1.m7031

theorem pass7037 : CheckedAt 7037 :=
  pass 7037 22253 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7037 K1.m7037 K2.m7037 K3.m7037 K4.m7037

theorem verified : Checked [7031, 7037] :=
  (Checked.cons pass7031 (Checked.cons pass7037 Checked.nil))

end
end EPI.Roster.Five.G7031
