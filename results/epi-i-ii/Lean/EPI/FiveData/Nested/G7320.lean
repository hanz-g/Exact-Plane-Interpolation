import EPI.FiveData.Parts.G7320K0
import EPI.FiveData.Parts.G7320K1
import EPI.FiveData.Parts.G7320K2
import EPI.FiveData.Parts.G7320K3
import EPI.FiveData.Parts.G7320K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7320, 7326]. -/
namespace EPI.Roster.Five.G7320
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7320 : CheckedAt 7320 :=
  pass 7320 23148 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7320 K3.m7320 K4.m7320 K0.m7320 K1.m7320

theorem pass7326 : CheckedAt 7326 :=
  pass 7326 23167 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7326 K1.m7326 K2.m7326 K3.m7326 K4.m7326

theorem verified : Checked [7320, 7326] :=
  (Checked.cons pass7320 (Checked.cons pass7326 Checked.nil))

end
end EPI.Roster.Five.G7320
