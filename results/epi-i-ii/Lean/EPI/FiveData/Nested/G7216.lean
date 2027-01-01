import EPI.FiveData.Parts.G7216K0
import EPI.FiveData.Parts.G7216K1
import EPI.FiveData.Parts.G7216K2
import EPI.FiveData.Parts.G7216K3
import EPI.FiveData.Parts.G7216K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7216, 7222, 7228, 7234, 7240]. -/
namespace EPI.Roster.Five.G7216
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7216 : CheckedAt 7216 :=
  pass 7216 22819 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7216 K4.m7216 K0.m7216 K1.m7216 K2.m7216

theorem pass7222 : CheckedAt 7222 :=
  pass 7222 22838 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7222 K2.m7222 K3.m7222 K4.m7222 K0.m7222

theorem pass7228 : CheckedAt 7228 :=
  pass 7228 22857 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7228 K0.m7228 K1.m7228 K2.m7228 K3.m7228

theorem pass7234 : CheckedAt 7234 :=
  pass 7234 22876 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7234 K3.m7234 K4.m7234 K0.m7234 K1.m7234

theorem pass7240 : CheckedAt 7240 :=
  pass 7240 22895 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7240 K1.m7240 K2.m7240 K3.m7240 K4.m7240

theorem verified : Checked [7216, 7222, 7228, 7234, 7240] :=
  (Checked.cons pass7216 (Checked.cons pass7222 (Checked.cons pass7228 (Checked.cons pass7234 (Checked.cons pass7240 Checked.nil)))))

end
end EPI.Roster.Five.G7216
