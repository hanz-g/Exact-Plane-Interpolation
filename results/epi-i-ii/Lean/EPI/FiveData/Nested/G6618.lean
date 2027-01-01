import EPI.FiveData.Parts.G6618K0
import EPI.FiveData.Parts.G6618K1
import EPI.FiveData.Parts.G6618K2
import EPI.FiveData.Parts.G6618K3
import EPI.FiveData.Parts.G6618K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6618, 6624, 6630, 6636, 6642]. -/
namespace EPI.Roster.Five.G6618
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6618 : CheckedAt 6618 :=
  pass 6618 20928 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6618 K4.m6618 K0.m6618 K1.m6618 K2.m6618

theorem pass6624 : CheckedAt 6624 :=
  pass 6624 20947 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6624 K2.m6624 K3.m6624 K4.m6624 K0.m6624

theorem pass6630 : CheckedAt 6630 :=
  pass 6630 20966 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6630 K0.m6630 K1.m6630 K2.m6630 K3.m6630

theorem pass6636 : CheckedAt 6636 :=
  pass 6636 20985 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6636 K3.m6636 K4.m6636 K0.m6636 K1.m6636

theorem pass6642 : CheckedAt 6642 :=
  pass 6642 21004 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6642 K1.m6642 K2.m6642 K3.m6642 K4.m6642

theorem verified : Checked [6618, 6624, 6630, 6636, 6642] :=
  (Checked.cons pass6618 (Checked.cons pass6624 (Checked.cons pass6630 (Checked.cons pass6636 (Checked.cons pass6642 Checked.nil)))))

end
end EPI.Roster.Five.G6618
