import EPI.FiveData.Parts.G7838K0
import EPI.FiveData.Parts.G7838K1
import EPI.FiveData.Parts.G7838K2
import EPI.FiveData.Parts.G7838K3
import EPI.FiveData.Parts.G7838K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7838, 7844, 7850, 7856]. -/
namespace EPI.Roster.Five.G7838
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7838 : CheckedAt 7838 :=
  pass 7838 24786 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7838 K2.m7838 K3.m7838 K4.m7838 K0.m7838

theorem pass7844 : CheckedAt 7844 :=
  pass 7844 24805 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7844 K0.m7844 K1.m7844 K2.m7844 K3.m7844

theorem pass7850 : CheckedAt 7850 :=
  pass 7850 24824 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7850 K3.m7850 K4.m7850 K0.m7850 K1.m7850

theorem pass7856 : CheckedAt 7856 :=
  pass 7856 24843 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7856 K1.m7856 K2.m7856 K3.m7856 K4.m7856

theorem verified : Checked [7838, 7844, 7850, 7856] :=
  (Checked.cons pass7838 (Checked.cons pass7844 (Checked.cons pass7850 (Checked.cons pass7856 Checked.nil))))

end
end EPI.Roster.Five.G7838
