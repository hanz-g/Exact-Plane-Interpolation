import EPI.FiveData.Parts.G7394K0
import EPI.FiveData.Parts.G7394K1
import EPI.FiveData.Parts.G7394K2
import EPI.FiveData.Parts.G7394K3
import EPI.FiveData.Parts.G7394K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7394, 7400]. -/
namespace EPI.Roster.Five.G7394
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7394 : CheckedAt 7394 :=
  pass 7394 23382 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7394 K3.m7394 K4.m7394 K0.m7394 K1.m7394

theorem pass7400 : CheckedAt 7400 :=
  pass 7400 23401 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7400 K1.m7400 K2.m7400 K3.m7400 K4.m7400

theorem verified : Checked [7394, 7400] :=
  (Checked.cons pass7394 (Checked.cons pass7400 Checked.nil))

end
end EPI.Roster.Five.G7394
