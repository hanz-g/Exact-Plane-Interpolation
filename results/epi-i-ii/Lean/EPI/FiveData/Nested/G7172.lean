import EPI.FiveData.Parts.G7172K0
import EPI.FiveData.Parts.G7172K1
import EPI.FiveData.Parts.G7172K2
import EPI.FiveData.Parts.G7172K3
import EPI.FiveData.Parts.G7172K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7172]. -/
namespace EPI.Roster.Five.G7172
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7172 : CheckedAt 7172 :=
  pass 7172 22680 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7172 K1.m7172 K2.m7172 K3.m7172 K4.m7172

theorem verified : Checked [7172] :=
  (Checked.cons pass7172 Checked.nil)

end
end EPI.Roster.Five.G7172
