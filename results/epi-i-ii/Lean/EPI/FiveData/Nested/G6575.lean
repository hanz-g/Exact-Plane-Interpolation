import EPI.FiveData.Parts.G6575K0
import EPI.FiveData.Parts.G6575K1
import EPI.FiveData.Parts.G6575K2
import EPI.FiveData.Parts.G6575K3
import EPI.FiveData.Parts.G6575K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6575, 6581, 6587, 6593]. -/
namespace EPI.Roster.Five.G6575
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6575 : CheckedAt 6575 :=
  pass 6575 20792 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6575 K2.m6575 K3.m6575 K4.m6575 K0.m6575

theorem pass6581 : CheckedAt 6581 :=
  pass 6581 20811 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6581 K0.m6581 K1.m6581 K2.m6581 K3.m6581

theorem pass6587 : CheckedAt 6587 :=
  pass 6587 20830 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6587 K3.m6587 K4.m6587 K0.m6587 K1.m6587

theorem pass6593 : CheckedAt 6593 :=
  pass 6593 20849 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6593 K1.m6593 K2.m6593 K3.m6593 K4.m6593

theorem verified : Checked [6575, 6581, 6587, 6593] :=
  (Checked.cons pass6575 (Checked.cons pass6581 (Checked.cons pass6587 (Checked.cons pass6593 Checked.nil))))

end
end EPI.Roster.Five.G6575
