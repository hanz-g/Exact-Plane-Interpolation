import EPI.FiveData.Parts.G6304K0
import EPI.FiveData.Parts.G6304K1
import EPI.FiveData.Parts.G6304K2
import EPI.FiveData.Parts.G6304K3
import EPI.FiveData.Parts.G6304K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6304, 6310, 6316]. -/
namespace EPI.Roster.Five.G6304
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6304 : CheckedAt 6304 :=
  pass 6304 19935 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6304 K0.m6304 K1.m6304 K2.m6304 K3.m6304

theorem pass6310 : CheckedAt 6310 :=
  pass 6310 19954 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6310 K3.m6310 K4.m6310 K0.m6310 K1.m6310

theorem pass6316 : CheckedAt 6316 :=
  pass 6316 19973 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6316 K1.m6316 K2.m6316 K3.m6316 K4.m6316

theorem verified : Checked [6304, 6310, 6316] :=
  (Checked.cons pass6304 (Checked.cons pass6310 (Checked.cons pass6316 Checked.nil)))

end
end EPI.Roster.Five.G6304
