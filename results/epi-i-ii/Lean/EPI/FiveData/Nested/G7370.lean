import EPI.FiveData.Parts.G7370K0
import EPI.FiveData.Parts.G7370K1
import EPI.FiveData.Parts.G7370K2
import EPI.FiveData.Parts.G7370K3
import EPI.FiveData.Parts.G7370K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7370, 7376, 7382, 7388]. -/
namespace EPI.Roster.Five.G7370
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7370 : CheckedAt 7370 :=
  pass 7370 23306 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7370 K2.m7370 K3.m7370 K4.m7370 K0.m7370

theorem pass7376 : CheckedAt 7376 :=
  pass 7376 23325 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7376 K0.m7376 K1.m7376 K2.m7376 K3.m7376

theorem pass7382 : CheckedAt 7382 :=
  pass 7382 23344 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7382 K3.m7382 K4.m7382 K0.m7382 K1.m7382

theorem pass7388 : CheckedAt 7388 :=
  pass 7388 23363 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7388 K1.m7388 K2.m7388 K3.m7388 K4.m7388

theorem verified : Checked [7370, 7376, 7382, 7388] :=
  (Checked.cons pass7370 (Checked.cons pass7376 (Checked.cons pass7382 (Checked.cons pass7388 Checked.nil))))

end
end EPI.Roster.Five.G7370
