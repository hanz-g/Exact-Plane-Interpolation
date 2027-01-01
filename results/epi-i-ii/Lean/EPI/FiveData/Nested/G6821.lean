import EPI.FiveData.Parts.G6821K0
import EPI.FiveData.Parts.G6821K1
import EPI.FiveData.Parts.G6821K2
import EPI.FiveData.Parts.G6821K3
import EPI.FiveData.Parts.G6821K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6821, 6827, 6833]. -/
namespace EPI.Roster.Five.G6821
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6821 : CheckedAt 6821 :=
  pass 6821 21570 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6821 K0.m6821 K1.m6821 K2.m6821 K3.m6821

theorem pass6827 : CheckedAt 6827 :=
  pass 6827 21589 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6827 K3.m6827 K4.m6827 K0.m6827 K1.m6827

theorem pass6833 : CheckedAt 6833 :=
  pass 6833 21608 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6833 K1.m6833 K2.m6833 K3.m6833 K4.m6833

theorem verified : Checked [6821, 6827, 6833] :=
  (Checked.cons pass6821 (Checked.cons pass6827 (Checked.cons pass6833 Checked.nil)))

end
end EPI.Roster.Five.G6821
