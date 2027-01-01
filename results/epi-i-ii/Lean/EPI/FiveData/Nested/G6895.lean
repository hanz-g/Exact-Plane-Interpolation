import EPI.FiveData.Parts.G6895K0
import EPI.FiveData.Parts.G6895K1
import EPI.FiveData.Parts.G6895K2
import EPI.FiveData.Parts.G6895K3
import EPI.FiveData.Parts.G6895K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6895, 6901, 6907]. -/
namespace EPI.Roster.Five.G6895
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6895 : CheckedAt 6895 :=
  pass 6895 21804 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6895 K0.m6895 K1.m6895 K2.m6895 K3.m6895

theorem pass6901 : CheckedAt 6901 :=
  pass 6901 21823 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6901 K3.m6901 K4.m6901 K0.m6901 K1.m6901

theorem pass6907 : CheckedAt 6907 :=
  pass 6907 21842 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6907 K1.m6907 K2.m6907 K3.m6907 K4.m6907

theorem verified : Checked [6895, 6901, 6907] :=
  (Checked.cons pass6895 (Checked.cons pass6901 (Checked.cons pass6907 Checked.nil)))

end
end EPI.Roster.Five.G6895
