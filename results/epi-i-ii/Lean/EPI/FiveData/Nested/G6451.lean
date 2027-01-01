import EPI.FiveData.Parts.G6451K0
import EPI.FiveData.Parts.G6451K1
import EPI.FiveData.Parts.G6451K2
import EPI.FiveData.Parts.G6451K3
import EPI.FiveData.Parts.G6451K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6451]. -/
namespace EPI.Roster.Five.G6451
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6451 : CheckedAt 6451 :=
  pass 6451 20400 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6451 K1.m6451 K2.m6451 K3.m6451 K4.m6451

theorem verified : Checked [6451] :=
  (Checked.cons pass6451 Checked.nil)

end
end EPI.Roster.Five.G6451
