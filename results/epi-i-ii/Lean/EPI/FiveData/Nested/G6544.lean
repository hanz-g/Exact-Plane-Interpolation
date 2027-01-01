import EPI.FiveData.Parts.G6544K0
import EPI.FiveData.Parts.G6544K1
import EPI.FiveData.Parts.G6544K2
import EPI.FiveData.Parts.G6544K3
import EPI.FiveData.Parts.G6544K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6544, 6550, 6556, 6562, 6568]. -/
namespace EPI.Roster.Five.G6544
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6544 : CheckedAt 6544 :=
  pass 6544 20694 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6544 K4.m6544 K0.m6544 K1.m6544 K2.m6544

theorem pass6550 : CheckedAt 6550 :=
  pass 6550 20713 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6550 K2.m6550 K3.m6550 K4.m6550 K0.m6550

theorem pass6556 : CheckedAt 6556 :=
  pass 6556 20732 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6556 K0.m6556 K1.m6556 K2.m6556 K3.m6556

theorem pass6562 : CheckedAt 6562 :=
  pass 6562 20751 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6562 K3.m6562 K4.m6562 K0.m6562 K1.m6562

theorem pass6568 : CheckedAt 6568 :=
  pass 6568 20770 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6568 K1.m6568 K2.m6568 K3.m6568 K4.m6568

theorem verified : Checked [6544, 6550, 6556, 6562, 6568] :=
  (Checked.cons pass6544 (Checked.cons pass6550 (Checked.cons pass6556 (Checked.cons pass6562 (Checked.cons pass6568 Checked.nil)))))

end
end EPI.Roster.Five.G6544
