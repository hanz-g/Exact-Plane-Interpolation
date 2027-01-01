import EPI.FiveData.Parts.G7893K0
import EPI.FiveData.Parts.G7893K1
import EPI.FiveData.Parts.G7893K2
import EPI.FiveData.Parts.G7893K3
import EPI.FiveData.Parts.G7893K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7893]. -/
namespace EPI.Roster.Five.G7893
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7893 : CheckedAt 7893 :=
  pass 7893 24960 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7893 K1.m7893 K2.m7893 K3.m7893 K4.m7893

theorem verified : Checked [7893] :=
  (Checked.cons pass7893 Checked.nil)

end
end EPI.Roster.Five.G7893
