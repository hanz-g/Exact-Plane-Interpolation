import EPI.FiveData.Parts.G6686K0
import EPI.FiveData.Parts.G6686K1
import EPI.FiveData.Parts.G6686K2
import EPI.FiveData.Parts.G6686K3
import EPI.FiveData.Parts.G6686K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6686]. -/
namespace EPI.Roster.Five.G6686
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6686 : CheckedAt 6686 :=
  pass 6686 21143 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6686 K1.m6686 K2.m6686 K3.m6686 K4.m6686

theorem verified : Checked [6686] :=
  (Checked.cons pass6686 Checked.nil)

end
end EPI.Roster.Five.G6686
