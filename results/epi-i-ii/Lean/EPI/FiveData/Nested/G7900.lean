import EPI.FiveData.Parts.G7900K0
import EPI.FiveData.Parts.G7900K1
import EPI.FiveData.Parts.G7900K2
import EPI.FiveData.Parts.G7900K3
import EPI.FiveData.Parts.G7900K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7900, 7906]. -/
namespace EPI.Roster.Five.G7900
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7900 : CheckedAt 7900 :=
  pass 7900 24982 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7900 K3.m7900 K4.m7900 K0.m7900 K1.m7900

theorem pass7906 : CheckedAt 7906 :=
  pass 7906 25001 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7906 K1.m7906 K2.m7906 K3.m7906 K4.m7906

theorem verified : Checked [7900, 7906] :=
  (Checked.cons pass7900 (Checked.cons pass7906 Checked.nil))

end
end EPI.Roster.Five.G7900
