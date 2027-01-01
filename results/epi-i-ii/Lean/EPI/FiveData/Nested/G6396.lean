import EPI.FiveData.Parts.G6396K0
import EPI.FiveData.Parts.G6396K1
import EPI.FiveData.Parts.G6396K2
import EPI.FiveData.Parts.G6396K3
import EPI.FiveData.Parts.G6396K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6396, 6402, 6408, 6414]. -/
namespace EPI.Roster.Five.G6396
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6396 : CheckedAt 6396 :=
  pass 6396 20226 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6396 K2.m6396 K3.m6396 K4.m6396 K0.m6396

theorem pass6402 : CheckedAt 6402 :=
  pass 6402 20245 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6402 K0.m6402 K1.m6402 K2.m6402 K3.m6402

theorem pass6408 : CheckedAt 6408 :=
  pass 6408 20264 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6408 K3.m6408 K4.m6408 K0.m6408 K1.m6408

theorem pass6414 : CheckedAt 6414 :=
  pass 6414 20283 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6414 K1.m6414 K2.m6414 K3.m6414 K4.m6414

theorem verified : Checked [6396, 6402, 6408, 6414] :=
  (Checked.cons pass6396 (Checked.cons pass6402 (Checked.cons pass6408 (Checked.cons pass6414 Checked.nil))))

end
end EPI.Roster.Five.G6396
