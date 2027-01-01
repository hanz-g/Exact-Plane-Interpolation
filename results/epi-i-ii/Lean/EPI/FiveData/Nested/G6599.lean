import EPI.FiveData.Parts.G6599K0
import EPI.FiveData.Parts.G6599K1
import EPI.FiveData.Parts.G6599K2
import EPI.FiveData.Parts.G6599K3
import EPI.FiveData.Parts.G6599K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6599, 6605]. -/
namespace EPI.Roster.Five.G6599
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6599 : CheckedAt 6599 :=
  pass 6599 20868 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6599 K3.m6599 K4.m6599 K0.m6599 K1.m6599

theorem pass6605 : CheckedAt 6605 :=
  pass 6605 20887 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6605 K1.m6605 K2.m6605 K3.m6605 K4.m6605

theorem verified : Checked [6599, 6605] :=
  (Checked.cons pass6599 (Checked.cons pass6605 Checked.nil))

end
end EPI.Roster.Five.G6599
