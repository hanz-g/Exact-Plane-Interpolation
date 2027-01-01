import EPI.FiveData.Parts.G6470K0
import EPI.FiveData.Parts.G6470K1
import EPI.FiveData.Parts.G6470K2
import EPI.FiveData.Parts.G6470K3
import EPI.FiveData.Parts.G6470K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6470, 6476, 6482, 6488]. -/
namespace EPI.Roster.Five.G6470
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6470 : CheckedAt 6470 :=
  pass 6470 20460 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6470 K2.m6470 K3.m6470 K4.m6470 K0.m6470

theorem pass6476 : CheckedAt 6476 :=
  pass 6476 20479 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6476 K0.m6476 K1.m6476 K2.m6476 K3.m6476

theorem pass6482 : CheckedAt 6482 :=
  pass 6482 20498 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6482 K3.m6482 K4.m6482 K0.m6482 K1.m6482

theorem pass6488 : CheckedAt 6488 :=
  pass 6488 20517 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6488 K1.m6488 K2.m6488 K3.m6488 K4.m6488

theorem verified : Checked [6470, 6476, 6482, 6488] :=
  (Checked.cons pass6470 (Checked.cons pass6476 (Checked.cons pass6482 (Checked.cons pass6488 Checked.nil))))

end
end EPI.Roster.Five.G6470
