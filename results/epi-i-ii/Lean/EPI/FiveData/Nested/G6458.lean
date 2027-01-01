import EPI.FiveData.Parts.G6458K0
import EPI.FiveData.Parts.G6458K1
import EPI.FiveData.Parts.G6458K2
import EPI.FiveData.Parts.G6458K3
import EPI.FiveData.Parts.G6458K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6458, 6464]. -/
namespace EPI.Roster.Five.G6458
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6458 : CheckedAt 6458 :=
  pass 6458 20422 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6458 K3.m6458 K4.m6458 K0.m6458 K1.m6458

theorem pass6464 : CheckedAt 6464 :=
  pass 6464 20441 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6464 K1.m6464 K2.m6464 K3.m6464 K4.m6464

theorem verified : Checked [6458, 6464] :=
  (Checked.cons pass6458 (Checked.cons pass6464 Checked.nil))

end
end EPI.Roster.Five.G6458
