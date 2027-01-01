import EPI.FiveData.Parts.G7098K0
import EPI.FiveData.Parts.G7098K1
import EPI.FiveData.Parts.G7098K2
import EPI.FiveData.Parts.G7098K3
import EPI.FiveData.Parts.G7098K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7098]. -/
namespace EPI.Roster.Five.G7098
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7098 : CheckedAt 7098 :=
  pass 7098 22446 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7098 K1.m7098 K2.m7098 K3.m7098 K4.m7098

theorem verified : Checked [7098] :=
  (Checked.cons pass7098 Checked.nil)

end
end EPI.Roster.Five.G7098
