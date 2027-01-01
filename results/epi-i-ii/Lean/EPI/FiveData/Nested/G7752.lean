import EPI.FiveData.Parts.G7752K0
import EPI.FiveData.Parts.G7752K1
import EPI.FiveData.Parts.G7752K2
import EPI.FiveData.Parts.G7752K3
import EPI.FiveData.Parts.G7752K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7752, 7758]. -/
namespace EPI.Roster.Five.G7752
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7752 : CheckedAt 7752 :=
  pass 7752 24514 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7752 K3.m7752 K4.m7752 K0.m7752 K1.m7752

theorem pass7758 : CheckedAt 7758 :=
  pass 7758 24533 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7758 K1.m7758 K2.m7758 K3.m7758 K4.m7758

theorem verified : Checked [7752, 7758] :=
  (Checked.cons pass7752 (Checked.cons pass7758 Checked.nil))

end
end EPI.Roster.Five.G7752
