import EPI.FiveData.Parts.G8017K0
import EPI.FiveData.Parts.G8017K1
import EPI.FiveData.Parts.G8017K2
import EPI.FiveData.Parts.G8017K3
import EPI.FiveData.Parts.G8017K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [8017, 8023, 8029, 8035]. -/
namespace EPI.Roster.Five.G8017
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass8017 : CheckedAt 8017 :=
  pass 8017 25352 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m8017 K2.m8017 K3.m8017 K4.m8017 K0.m8017

theorem pass8023 : CheckedAt 8023 :=
  pass 8023 25371 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m8023 K0.m8023 K1.m8023 K2.m8023 K3.m8023

theorem pass8029 : CheckedAt 8029 :=
  pass 8029 25390 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m8029 K3.m8029 K4.m8029 K0.m8029 K1.m8029

theorem pass8035 : CheckedAt 8035 :=
  pass 8035 25409 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8035 K1.m8035 K2.m8035 K3.m8035 K4.m8035

theorem verified : Checked [8017, 8023, 8029, 8035] :=
  (Checked.cons pass8017 (Checked.cons pass8023 (Checked.cons pass8029 (Checked.cons pass8035 Checked.nil))))

end
end EPI.Roster.Five.G8017
