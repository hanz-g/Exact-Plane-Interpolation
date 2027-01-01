import EPI.FiveData.Parts.G6766K0
import EPI.FiveData.Parts.G6766K1
import EPI.FiveData.Parts.G6766K2
import EPI.FiveData.Parts.G6766K3
import EPI.FiveData.Parts.G6766K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6766, 6772, 6778, 6784, 6790, 6796]. -/
namespace EPI.Roster.Five.G6766
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6766 : CheckedAt 6766 :=
  pass 6766 21396 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6766 K1.m6766 K2.m6766 K3.m6766 K4.m6766

theorem pass6772 : CheckedAt 6772 :=
  pass 6772 21415 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6772 K4.m6772 K0.m6772 K1.m6772 K2.m6772

theorem pass6778 : CheckedAt 6778 :=
  pass 6778 21434 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6778 K2.m6778 K3.m6778 K4.m6778 K0.m6778

theorem pass6784 : CheckedAt 6784 :=
  pass 6784 21453 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6784 K0.m6784 K1.m6784 K2.m6784 K3.m6784

theorem pass6790 : CheckedAt 6790 :=
  pass 6790 21472 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6790 K3.m6790 K4.m6790 K0.m6790 K1.m6790

theorem pass6796 : CheckedAt 6796 :=
  pass 6796 21491 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6796 K1.m6796 K2.m6796 K3.m6796 K4.m6796

theorem verified : Checked [6766, 6772, 6778, 6784, 6790, 6796] :=
  (Checked.cons pass6766 (Checked.cons pass6772 (Checked.cons pass6778 (Checked.cons pass6784 (Checked.cons pass6790 (Checked.cons pass6796 Checked.nil))))))

end
end EPI.Roster.Five.G6766
