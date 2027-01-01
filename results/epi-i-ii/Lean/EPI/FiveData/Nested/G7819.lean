import EPI.FiveData.Parts.G7819K0
import EPI.FiveData.Parts.G7819K1
import EPI.FiveData.Parts.G7819K2
import EPI.FiveData.Parts.G7819K3
import EPI.FiveData.Parts.G7819K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7819]. -/
namespace EPI.Roster.Five.G7819
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7819 : CheckedAt 7819 :=
  pass 7819 24726 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7819 K1.m7819 K2.m7819 K3.m7819 K4.m7819

theorem verified : Checked [7819] :=
  (Checked.cons pass7819 Checked.nil)

end
end EPI.Roster.Five.G7819
