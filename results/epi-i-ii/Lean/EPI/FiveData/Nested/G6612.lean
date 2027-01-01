import EPI.FiveData.Parts.G6612K0
import EPI.FiveData.Parts.G6612K1
import EPI.FiveData.Parts.G6612K2
import EPI.FiveData.Parts.G6612K3
import EPI.FiveData.Parts.G6612K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6612]. -/
namespace EPI.Roster.Five.G6612
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6612 : CheckedAt 6612 :=
  pass 6612 20909 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6612 K1.m6612 K2.m6612 K3.m6612 K4.m6612

theorem verified : Checked [6612] :=
  (Checked.cons pass6612 Checked.nil)

end
end EPI.Roster.Five.G6612
