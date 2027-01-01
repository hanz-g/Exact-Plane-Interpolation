import EPI.FiveData.Parts.G7253K0
import EPI.FiveData.Parts.G7253K1
import EPI.FiveData.Parts.G7253K2
import EPI.FiveData.Parts.G7253K3
import EPI.FiveData.Parts.G7253K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7253, 7259]. -/
namespace EPI.Roster.Five.G7253
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7253 : CheckedAt 7253 :=
  pass 7253 22936 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7253 K3.m7253 K4.m7253 K0.m7253 K1.m7253

theorem pass7259 : CheckedAt 7259 :=
  pass 7259 22955 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7259 K1.m7259 K2.m7259 K3.m7259 K4.m7259

theorem verified : Checked [7253, 7259] :=
  (Checked.cons pass7253 (Checked.cons pass7259 Checked.nil))

end
end EPI.Roster.Five.G7253
