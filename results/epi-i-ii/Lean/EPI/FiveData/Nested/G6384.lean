import EPI.FiveData.Parts.G6384K0
import EPI.FiveData.Parts.G6384K1
import EPI.FiveData.Parts.G6384K2
import EPI.FiveData.Parts.G6384K3
import EPI.FiveData.Parts.G6384K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6384, 6390]. -/
namespace EPI.Roster.Five.G6384
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6384 : CheckedAt 6384 :=
  pass 6384 20188 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6384 K3.m6384 K4.m6384 K0.m6384 K1.m6384

theorem pass6390 : CheckedAt 6390 :=
  pass 6390 20207 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6390 K1.m6390 K2.m6390 K3.m6390 K4.m6390

theorem verified : Checked [6384, 6390] :=
  (Checked.cons pass6384 (Checked.cons pass6390 Checked.nil))

end
end EPI.Roster.Five.G6384
