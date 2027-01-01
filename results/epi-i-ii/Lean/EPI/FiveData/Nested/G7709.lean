import EPI.FiveData.Parts.G7709K0
import EPI.FiveData.Parts.G7709K1
import EPI.FiveData.Parts.G7709K2
import EPI.FiveData.Parts.G7709K3
import EPI.FiveData.Parts.G7709K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7709, 7715, 7721, 7727, 7733, 7739]. -/
namespace EPI.Roster.Five.G7709
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7709 : CheckedAt 7709 :=
  pass 7709 24378 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7709 K1.m7709 K2.m7709 K3.m7709 K4.m7709

theorem pass7715 : CheckedAt 7715 :=
  pass 7715 24397 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7715 K4.m7715 K0.m7715 K1.m7715 K2.m7715

theorem pass7721 : CheckedAt 7721 :=
  pass 7721 24416 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7721 K2.m7721 K3.m7721 K4.m7721 K0.m7721

theorem pass7727 : CheckedAt 7727 :=
  pass 7727 24435 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7727 K0.m7727 K1.m7727 K2.m7727 K3.m7727

theorem pass7733 : CheckedAt 7733 :=
  pass 7733 24454 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7733 K3.m7733 K4.m7733 K0.m7733 K1.m7733

theorem pass7739 : CheckedAt 7739 :=
  pass 7739 24473 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7739 K1.m7739 K2.m7739 K3.m7739 K4.m7739

theorem verified : Checked [7709, 7715, 7721, 7727, 7733, 7739] :=
  (Checked.cons pass7709 (Checked.cons pass7715 (Checked.cons pass7721 (Checked.cons pass7727 (Checked.cons pass7733 (Checked.cons pass7739 Checked.nil))))))

end
end EPI.Roster.Five.G7709
