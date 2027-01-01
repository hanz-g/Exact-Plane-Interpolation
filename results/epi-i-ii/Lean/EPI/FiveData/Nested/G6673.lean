import EPI.FiveData.Parts.G6673K0
import EPI.FiveData.Parts.G6673K1
import EPI.FiveData.Parts.G6673K2
import EPI.FiveData.Parts.G6673K3
import EPI.FiveData.Parts.G6673K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6673, 6679]. -/
namespace EPI.Roster.Five.G6673
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6673 : CheckedAt 6673 :=
  pass 6673 21102 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6673 K3.m6673 K4.m6673 K0.m6673 K1.m6673

theorem pass6679 : CheckedAt 6679 :=
  pass 6679 21121 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6679 K1.m6679 K2.m6679 K3.m6679 K4.m6679

theorem verified : Checked [6673, 6679] :=
  (Checked.cons pass6673 (Checked.cons pass6679 Checked.nil))

end
end EPI.Roster.Five.G6673
