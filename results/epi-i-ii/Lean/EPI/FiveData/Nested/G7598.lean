import EPI.FiveData.Parts.G7598K0
import EPI.FiveData.Parts.G7598K1
import EPI.FiveData.Parts.G7598K2
import EPI.FiveData.Parts.G7598K3
import EPI.FiveData.Parts.G7598K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7598, 7604, 7610]. -/
namespace EPI.Roster.Five.G7598
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7598 : CheckedAt 7598 :=
  pass 7598 24027 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7598 K0.m7598 K1.m7598 K2.m7598 K3.m7598

theorem pass7604 : CheckedAt 7604 :=
  pass 7604 24046 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7604 K3.m7604 K4.m7604 K0.m7604 K1.m7604

theorem pass7610 : CheckedAt 7610 :=
  pass 7610 24065 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7610 K1.m7610 K2.m7610 K3.m7610 K4.m7610

theorem verified : Checked [7598, 7604, 7610] :=
  (Checked.cons pass7598 (Checked.cons pass7604 (Checked.cons pass7610 Checked.nil)))

end
end EPI.Roster.Five.G7598
