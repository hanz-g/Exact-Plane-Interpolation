import EPI.FiveData.Parts.G7068K0
import EPI.FiveData.Parts.G7068K1
import EPI.FiveData.Parts.G7068K2
import EPI.FiveData.Parts.G7068K3
import EPI.FiveData.Parts.G7068K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7068, 7074, 7080, 7086, 7092]. -/
namespace EPI.Roster.Five.G7068
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7068 : CheckedAt 7068 :=
  pass 7068 22351 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7068 K4.m7068 K0.m7068 K1.m7068 K2.m7068

theorem pass7074 : CheckedAt 7074 :=
  pass 7074 22370 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7074 K2.m7074 K3.m7074 K4.m7074 K0.m7074

theorem pass7080 : CheckedAt 7080 :=
  pass 7080 22389 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7080 K0.m7080 K1.m7080 K2.m7080 K3.m7080

theorem pass7086 : CheckedAt 7086 :=
  pass 7086 22408 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7086 K3.m7086 K4.m7086 K0.m7086 K1.m7086

theorem pass7092 : CheckedAt 7092 :=
  pass 7092 22427 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7092 K1.m7092 K2.m7092 K3.m7092 K4.m7092

theorem verified : Checked [7068, 7074, 7080, 7086, 7092] :=
  (Checked.cons pass7068 (Checked.cons pass7074 (Checked.cons pass7080 (Checked.cons pass7086 (Checked.cons pass7092 Checked.nil)))))

end
end EPI.Roster.Five.G7068
