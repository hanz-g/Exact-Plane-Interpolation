import EPI.FiveData.Parts.G7339K0
import EPI.FiveData.Parts.G7339K1
import EPI.FiveData.Parts.G7339K2
import EPI.FiveData.Parts.G7339K3
import EPI.FiveData.Parts.G7339K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7339, 7345, 7351, 7357, 7363]. -/
namespace EPI.Roster.Five.G7339
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7339 : CheckedAt 7339 :=
  pass 7339 23208 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7339 K4.m7339 K0.m7339 K1.m7339 K2.m7339

theorem pass7345 : CheckedAt 7345 :=
  pass 7345 23227 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7345 K2.m7345 K3.m7345 K4.m7345 K0.m7345

theorem pass7351 : CheckedAt 7351 :=
  pass 7351 23246 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7351 K0.m7351 K1.m7351 K2.m7351 K3.m7351

theorem pass7357 : CheckedAt 7357 :=
  pass 7357 23265 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7357 K3.m7357 K4.m7357 K0.m7357 K1.m7357

theorem pass7363 : CheckedAt 7363 :=
  pass 7363 23284 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7363 K1.m7363 K2.m7363 K3.m7363 K4.m7363

theorem verified : Checked [7339, 7345, 7351, 7357, 7363] :=
  (Checked.cons pass7339 (Checked.cons pass7345 (Checked.cons pass7351 (Checked.cons pass7357 (Checked.cons pass7363 Checked.nil)))))

end
end EPI.Roster.Five.G7339
