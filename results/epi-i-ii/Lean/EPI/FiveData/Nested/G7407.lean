import EPI.FiveData.Parts.G7407K0
import EPI.FiveData.Parts.G7407K1
import EPI.FiveData.Parts.G7407K2
import EPI.FiveData.Parts.G7407K3
import EPI.FiveData.Parts.G7407K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7407]. -/
namespace EPI.Roster.Five.G7407
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7407 : CheckedAt 7407 :=
  pass 7407 23423 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7407 K1.m7407 K2.m7407 K3.m7407 K4.m7407

theorem verified : Checked [7407] :=
  (Checked.cons pass7407 Checked.nil)

end
end EPI.Roster.Five.G7407
