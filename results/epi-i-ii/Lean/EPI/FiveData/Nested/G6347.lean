import EPI.FiveData.Parts.G6347K0
import EPI.FiveData.Parts.G6347K1
import EPI.FiveData.Parts.G6347K2
import EPI.FiveData.Parts.G6347K3
import EPI.FiveData.Parts.G6347K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6347, 6353, 6359, 6365, 6371]. -/
namespace EPI.Roster.Five.G6347
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6347 : CheckedAt 6347 :=
  pass 6347 20071 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6347 K4.m6347 K0.m6347 K1.m6347 K2.m6347

theorem pass6353 : CheckedAt 6353 :=
  pass 6353 20090 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6353 K2.m6353 K3.m6353 K4.m6353 K0.m6353

theorem pass6359 : CheckedAt 6359 :=
  pass 6359 20109 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6359 K0.m6359 K1.m6359 K2.m6359 K3.m6359

theorem pass6365 : CheckedAt 6365 :=
  pass 6365 20128 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6365 K3.m6365 K4.m6365 K0.m6365 K1.m6365

theorem pass6371 : CheckedAt 6371 :=
  pass 6371 20147 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6371 K1.m6371 K2.m6371 K3.m6371 K4.m6371

theorem verified : Checked [6347, 6353, 6359, 6365, 6371] :=
  (Checked.cons pass6347 (Checked.cons pass6353 (Checked.cons pass6359 (Checked.cons pass6365 (Checked.cons pass6371 Checked.nil)))))

end
end EPI.Roster.Five.G6347
