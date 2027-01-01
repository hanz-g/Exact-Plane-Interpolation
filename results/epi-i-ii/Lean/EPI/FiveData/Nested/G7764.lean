import EPI.FiveData.Parts.G7764K0
import EPI.FiveData.Parts.G7764K1
import EPI.FiveData.Parts.G7764K2
import EPI.FiveData.Parts.G7764K3
import EPI.FiveData.Parts.G7764K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7764, 7770, 7776, 7782]. -/
namespace EPI.Roster.Five.G7764
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7764 : CheckedAt 7764 :=
  pass 7764 24552 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7764 K2.m7764 K3.m7764 K4.m7764 K0.m7764

theorem pass7770 : CheckedAt 7770 :=
  pass 7770 24571 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7770 K0.m7770 K1.m7770 K2.m7770 K3.m7770

theorem pass7776 : CheckedAt 7776 :=
  pass 7776 24590 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7776 K3.m7776 K4.m7776 K0.m7776 K1.m7776

theorem pass7782 : CheckedAt 7782 :=
  pass 7782 24609 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7782 K1.m7782 K2.m7782 K3.m7782 K4.m7782

theorem verified : Checked [7764, 7770, 7776, 7782] :=
  (Checked.cons pass7764 (Checked.cons pass7770 (Checked.cons pass7776 (Checked.cons pass7782 Checked.nil))))

end
end EPI.Roster.Five.G7764
