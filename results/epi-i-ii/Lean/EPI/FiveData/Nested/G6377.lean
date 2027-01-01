import EPI.FiveData.Parts.G6377K0
import EPI.FiveData.Parts.G6377K1
import EPI.FiveData.Parts.G6377K2
import EPI.FiveData.Parts.G6377K3
import EPI.FiveData.Parts.G6377K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6377]. -/
namespace EPI.Roster.Five.G6377
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6377 : CheckedAt 6377 :=
  pass 6377 20166 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6377 K1.m6377 K2.m6377 K3.m6377 K4.m6377

theorem verified : Checked [6377] :=
  (Checked.cons pass6377 Checked.nil)

end
end EPI.Roster.Five.G6377
