import EPI.FiveData.Parts.G7413K0
import EPI.FiveData.Parts.G7413K1
import EPI.FiveData.Parts.G7413K2
import EPI.FiveData.Parts.G7413K3
import EPI.FiveData.Parts.G7413K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7413, 7419, 7425, 7431, 7437]. -/
namespace EPI.Roster.Five.G7413
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7413 : CheckedAt 7413 :=
  pass 7413 23442 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7413 K4.m7413 K0.m7413 K1.m7413 K2.m7413

theorem pass7419 : CheckedAt 7419 :=
  pass 7419 23461 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7419 K2.m7419 K3.m7419 K4.m7419 K0.m7419

theorem pass7425 : CheckedAt 7425 :=
  pass 7425 23480 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7425 K0.m7425 K1.m7425 K2.m7425 K3.m7425

theorem pass7431 : CheckedAt 7431 :=
  pass 7431 23499 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7431 K3.m7431 K4.m7431 K0.m7431 K1.m7431

theorem pass7437 : CheckedAt 7437 :=
  pass 7437 23518 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7437 K1.m7437 K2.m7437 K3.m7437 K4.m7437

theorem verified : Checked [7413, 7419, 7425, 7431, 7437] :=
  (Checked.cons pass7413 (Checked.cons pass7419 (Checked.cons pass7425 (Checked.cons pass7431 (Checked.cons pass7437 Checked.nil)))))

end
end EPI.Roster.Five.G7413
