import EPI.FiveData.Parts.G6532K0
import EPI.FiveData.Parts.G6532K1
import EPI.FiveData.Parts.G6532K2
import EPI.FiveData.Parts.G6532K3
import EPI.FiveData.Parts.G6532K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6532, 6538]. -/
namespace EPI.Roster.Five.G6532
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6532 : CheckedAt 6532 :=
  pass 6532 20656 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6532 K3.m6532 K4.m6532 K0.m6532 K1.m6532

theorem pass6538 : CheckedAt 6538 :=
  pass 6538 20675 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6538 K1.m6538 K2.m6538 K3.m6538 K4.m6538

theorem verified : Checked [6532, 6538] :=
  (Checked.cons pass6532 (Checked.cons pass6538 Checked.nil))

end
end EPI.Roster.Five.G6532
