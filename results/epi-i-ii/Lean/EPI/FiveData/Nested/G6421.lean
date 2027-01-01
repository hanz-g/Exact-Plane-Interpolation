import EPI.FiveData.Parts.G6421K0
import EPI.FiveData.Parts.G6421K1
import EPI.FiveData.Parts.G6421K2
import EPI.FiveData.Parts.G6421K3
import EPI.FiveData.Parts.G6421K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6421, 6427, 6433, 6439, 6445]. -/
namespace EPI.Roster.Five.G6421
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6421 : CheckedAt 6421 :=
  pass 6421 20305 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6421 K4.m6421 K0.m6421 K1.m6421 K2.m6421

theorem pass6427 : CheckedAt 6427 :=
  pass 6427 20324 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6427 K2.m6427 K3.m6427 K4.m6427 K0.m6427

theorem pass6433 : CheckedAt 6433 :=
  pass 6433 20343 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6433 K0.m6433 K1.m6433 K2.m6433 K3.m6433

theorem pass6439 : CheckedAt 6439 :=
  pass 6439 20362 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6439 K3.m6439 K4.m6439 K0.m6439 K1.m6439

theorem pass6445 : CheckedAt 6445 :=
  pass 6445 20381 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6445 K1.m6445 K2.m6445 K3.m6445 K4.m6445

theorem verified : Checked [6421, 6427, 6433, 6439, 6445] :=
  (Checked.cons pass6421 (Checked.cons pass6427 (Checked.cons pass6433 (Checked.cons pass6439 (Checked.cons pass6445 Checked.nil)))))

end
end EPI.Roster.Five.G6421
