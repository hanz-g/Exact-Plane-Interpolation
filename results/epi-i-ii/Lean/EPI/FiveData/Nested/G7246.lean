import EPI.FiveData.Parts.G7246K0
import EPI.FiveData.Parts.G7246K1
import EPI.FiveData.Parts.G7246K2
import EPI.FiveData.Parts.G7246K3
import EPI.FiveData.Parts.G7246K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7246]. -/
namespace EPI.Roster.Five.G7246
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7246 : CheckedAt 7246 :=
  pass 7246 22914 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7246 K1.m7246 K2.m7246 K3.m7246 K4.m7246

theorem verified : Checked [7246] :=
  (Checked.cons pass7246 Checked.nil)

end
end EPI.Roster.Five.G7246
