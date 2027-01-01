import EPI.FiveData.Parts.G7826K0
import EPI.FiveData.Parts.G7826K1
import EPI.FiveData.Parts.G7826K2
import EPI.FiveData.Parts.G7826K3
import EPI.FiveData.Parts.G7826K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7826, 7832]. -/
namespace EPI.Roster.Five.G7826
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7826 : CheckedAt 7826 :=
  pass 7826 24748 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7826 K3.m7826 K4.m7826 K0.m7826 K1.m7826

theorem pass7832 : CheckedAt 7832 :=
  pass 7832 24767 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7832 K1.m7832 K2.m7832 K3.m7832 K4.m7832

theorem verified : Checked [7826, 7832] :=
  (Checked.cons pass7826 (Checked.cons pass7832 Checked.nil))

end
end EPI.Roster.Five.G7826
