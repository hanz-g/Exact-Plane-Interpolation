import EPI.FiveData.Parts.G7789K0
import EPI.FiveData.Parts.G7789K1
import EPI.FiveData.Parts.G7789K2
import EPI.FiveData.Parts.G7789K3
import EPI.FiveData.Parts.G7789K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7789, 7795, 7801, 7807, 7813]. -/
namespace EPI.Roster.Five.G7789
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7789 : CheckedAt 7789 :=
  pass 7789 24631 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7789 K4.m7789 K0.m7789 K1.m7789 K2.m7789

theorem pass7795 : CheckedAt 7795 :=
  pass 7795 24650 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7795 K2.m7795 K3.m7795 K4.m7795 K0.m7795

theorem pass7801 : CheckedAt 7801 :=
  pass 7801 24669 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7801 K0.m7801 K1.m7801 K2.m7801 K3.m7801

theorem pass7807 : CheckedAt 7807 :=
  pass 7807 24688 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7807 K3.m7807 K4.m7807 K0.m7807 K1.m7807

theorem pass7813 : CheckedAt 7813 :=
  pass 7813 24707 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7813 K1.m7813 K2.m7813 K3.m7813 K4.m7813

theorem verified : Checked [7789, 7795, 7801, 7807, 7813] :=
  (Checked.cons pass7789 (Checked.cons pass7795 (Checked.cons pass7801 (Checked.cons pass7807 (Checked.cons pass7813 Checked.nil)))))

end
end EPI.Roster.Five.G7789
