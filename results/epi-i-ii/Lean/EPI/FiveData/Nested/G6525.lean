import EPI.FiveData.Parts.G6525K0
import EPI.FiveData.Parts.G6525K1
import EPI.FiveData.Parts.G6525K2
import EPI.FiveData.Parts.G6525K3
import EPI.FiveData.Parts.G6525K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6525]. -/
namespace EPI.Roster.Five.G6525
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6525 : CheckedAt 6525 :=
  pass 6525 20634 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6525 K1.m6525 K2.m6525 K3.m6525 K4.m6525

theorem verified : Checked [6525] :=
  (Checked.cons pass6525 Checked.nil)

end
end EPI.Roster.Five.G6525
