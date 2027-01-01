import EPI.FiveData.Parts.G7265K0
import EPI.FiveData.Parts.G7265K1
import EPI.FiveData.Parts.G7265K2
import EPI.FiveData.Parts.G7265K3
import EPI.FiveData.Parts.G7265K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7265, 7271, 7277, 7283, 7289]. -/
namespace EPI.Roster.Five.G7265
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7265 : CheckedAt 7265 :=
  pass 7265 22974 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7265 K4.m7265 K0.m7265 K1.m7265 K2.m7265

theorem pass7271 : CheckedAt 7271 :=
  pass 7271 22993 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7271 K2.m7271 K3.m7271 K4.m7271 K0.m7271

theorem pass7277 : CheckedAt 7277 :=
  pass 7277 23012 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7277 K0.m7277 K1.m7277 K2.m7277 K3.m7277

theorem pass7283 : CheckedAt 7283 :=
  pass 7283 23031 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7283 K3.m7283 K4.m7283 K0.m7283 K1.m7283

theorem pass7289 : CheckedAt 7289 :=
  pass 7289 23050 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7289 K1.m7289 K2.m7289 K3.m7289 K4.m7289

theorem verified : Checked [7265, 7271, 7277, 7283, 7289] :=
  (Checked.cons pass7265 (Checked.cons pass7271 (Checked.cons pass7277 (Checked.cons pass7283 (Checked.cons pass7289 Checked.nil)))))

end
end EPI.Roster.Five.G7265
