import EPI.FiveData.Parts.G7333K0
import EPI.FiveData.Parts.G7333K1
import EPI.FiveData.Parts.G7333K2
import EPI.FiveData.Parts.G7333K3
import EPI.FiveData.Parts.G7333K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7333]. -/
namespace EPI.Roster.Five.G7333
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7333 : CheckedAt 7333 :=
  pass 7333 23189 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7333 K1.m7333 K2.m7333 K3.m7333 K4.m7333

theorem verified : Checked [7333] :=
  (Checked.cons pass7333 Checked.nil)

end
end EPI.Roster.Five.G7333
