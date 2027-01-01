import EPI.FiveData.Parts.G7616K0
import EPI.FiveData.Parts.G7616K1
import EPI.FiveData.Parts.G7616K2
import EPI.FiveData.Parts.G7616K3
import EPI.FiveData.Parts.G7616K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7616, 7622, 7628]. -/
namespace EPI.Roster.Five.G7616
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7616 : CheckedAt 7616 :=
  pass 7616 24084 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7616 K0.m7616 K1.m7616 K2.m7616 K3.m7616

theorem pass7622 : CheckedAt 7622 :=
  pass 7622 24103 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7622 K3.m7622 K4.m7622 K0.m7622 K1.m7622

theorem pass7628 : CheckedAt 7628 :=
  pass 7628 24122 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7628 K1.m7628 K2.m7628 K3.m7628 K4.m7628

theorem verified : Checked [7616, 7622, 7628] :=
  (Checked.cons pass7616 (Checked.cons pass7622 (Checked.cons pass7628 Checked.nil)))

end
end EPI.Roster.Five.G7616
