import EPI.FiveData.Parts.G7672K0
import EPI.FiveData.Parts.G7672K1
import EPI.FiveData.Parts.G7672K2
import EPI.FiveData.Parts.G7672K3
import EPI.FiveData.Parts.G7672K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7672, 7678, 7684]. -/
namespace EPI.Roster.Five.G7672
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7672 : CheckedAt 7672 :=
  pass 7672 24261 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7672 K0.m7672 K1.m7672 K2.m7672 K3.m7672

theorem pass7678 : CheckedAt 7678 :=
  pass 7678 24280 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7678 K3.m7678 K4.m7678 K0.m7678 K1.m7678

theorem pass7684 : CheckedAt 7684 :=
  pass 7684 24299 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7684 K1.m7684 K2.m7684 K3.m7684 K4.m7684

theorem verified : Checked [7672, 7678, 7684] :=
  (Checked.cons pass7672 (Checked.cons pass7678 (Checked.cons pass7684 Checked.nil)))

end
end EPI.Roster.Five.G7672
