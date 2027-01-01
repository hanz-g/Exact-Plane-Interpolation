import EPI.FiveData.Parts.G7745K0
import EPI.FiveData.Parts.G7745K1
import EPI.FiveData.Parts.G7745K2
import EPI.FiveData.Parts.G7745K3
import EPI.FiveData.Parts.G7745K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7745]. -/
namespace EPI.Roster.Five.G7745
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7745 : CheckedAt 7745 :=
  pass 7745 24492 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7745 K1.m7745 K2.m7745 K3.m7745 K4.m7745

theorem verified : Checked [7745] :=
  (Checked.cons pass7745 Checked.nil)

end
end EPI.Roster.Five.G7745
