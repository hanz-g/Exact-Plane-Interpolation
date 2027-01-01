import EPI.FiveData.Parts.G7105K0
import EPI.FiveData.Parts.G7105K1
import EPI.FiveData.Parts.G7105K2
import EPI.FiveData.Parts.G7105K3
import EPI.FiveData.Parts.G7105K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7105, 7111]. -/
namespace EPI.Roster.Five.G7105
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7105 : CheckedAt 7105 :=
  pass 7105 22468 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7105 K3.m7105 K4.m7105 K0.m7105 K1.m7105

theorem pass7111 : CheckedAt 7111 :=
  pass 7111 22487 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7111 K1.m7111 K2.m7111 K3.m7111 K4.m7111

theorem verified : Checked [7105, 7111] :=
  (Checked.cons pass7105 (Checked.cons pass7111 Checked.nil))

end
end EPI.Roster.Five.G7105
