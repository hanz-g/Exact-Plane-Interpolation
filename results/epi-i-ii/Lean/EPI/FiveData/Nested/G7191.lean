import EPI.FiveData.Parts.G7191K0
import EPI.FiveData.Parts.G7191K1
import EPI.FiveData.Parts.G7191K2
import EPI.FiveData.Parts.G7191K3
import EPI.FiveData.Parts.G7191K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7191, 7197, 7203, 7209]. -/
namespace EPI.Roster.Five.G7191
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7191 : CheckedAt 7191 :=
  pass 7191 22740 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7191 K2.m7191 K3.m7191 K4.m7191 K0.m7191

theorem pass7197 : CheckedAt 7197 :=
  pass 7197 22759 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7197 K0.m7197 K1.m7197 K2.m7197 K3.m7197

theorem pass7203 : CheckedAt 7203 :=
  pass 7203 22778 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7203 K3.m7203 K4.m7203 K0.m7203 K1.m7203

theorem pass7209 : CheckedAt 7209 :=
  pass 7209 22797 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7209 K1.m7209 K2.m7209 K3.m7209 K4.m7209

theorem verified : Checked [7191, 7197, 7203, 7209] :=
  (Checked.cons pass7191 (Checked.cons pass7197 (Checked.cons pass7203 (Checked.cons pass7209 Checked.nil))))

end
end EPI.Roster.Five.G7191
