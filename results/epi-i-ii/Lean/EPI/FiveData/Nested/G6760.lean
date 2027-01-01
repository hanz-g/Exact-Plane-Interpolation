import EPI.FiveData.Parts.G6760K0
import EPI.FiveData.Parts.G6760K1
import EPI.FiveData.Parts.G6760K2
import EPI.FiveData.Parts.G6760K3
import EPI.FiveData.Parts.G6760K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6760]. -/
namespace EPI.Roster.Five.G6760
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6760 : CheckedAt 6760 :=
  pass 6760 21377 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6760 K1.m6760 K2.m6760 K3.m6760 K4.m6760

theorem verified : Checked [6760] :=
  (Checked.cons pass6760 Checked.nil)

end
end EPI.Roster.Five.G6760
