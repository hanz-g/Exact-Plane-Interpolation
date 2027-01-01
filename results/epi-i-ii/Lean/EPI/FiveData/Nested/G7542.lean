import EPI.FiveData.Parts.G7542K0
import EPI.FiveData.Parts.G7542K1
import EPI.FiveData.Parts.G7542K2
import EPI.FiveData.Parts.G7542K3
import EPI.FiveData.Parts.G7542K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7542, 7548, 7554]. -/
namespace EPI.Roster.Five.G7542
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7542 : CheckedAt 7542 :=
  pass 7542 23850 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7542 K0.m7542 K1.m7542 K2.m7542 K3.m7542

theorem pass7548 : CheckedAt 7548 :=
  pass 7548 23869 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7548 K3.m7548 K4.m7548 K0.m7548 K1.m7548

theorem pass7554 : CheckedAt 7554 :=
  pass 7554 23888 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7554 K1.m7554 K2.m7554 K3.m7554 K4.m7554

theorem verified : Checked [7542, 7548, 7554] :=
  (Checked.cons pass7542 (Checked.cons pass7548 (Checked.cons pass7554 Checked.nil)))

end
end EPI.Roster.Five.G7542
