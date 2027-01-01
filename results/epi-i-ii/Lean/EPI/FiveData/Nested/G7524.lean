import EPI.FiveData.Parts.G7524K0
import EPI.FiveData.Parts.G7524K1
import EPI.FiveData.Parts.G7524K2
import EPI.FiveData.Parts.G7524K3
import EPI.FiveData.Parts.G7524K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7524, 7530, 7536]. -/
namespace EPI.Roster.Five.G7524
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7524 : CheckedAt 7524 :=
  pass 7524 23793 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7524 K0.m7524 K1.m7524 K2.m7524 K3.m7524

theorem pass7530 : CheckedAt 7530 :=
  pass 7530 23812 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7530 K3.m7530 K4.m7530 K0.m7530 K1.m7530

theorem pass7536 : CheckedAt 7536 :=
  pass 7536 23831 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7536 K1.m7536 K2.m7536 K3.m7536 K4.m7536

theorem verified : Checked [7524, 7530, 7536] :=
  (Checked.cons pass7524 (Checked.cons pass7530 (Checked.cons pass7536 Checked.nil)))

end
end EPI.Roster.Five.G7524
