import EPI.FiveData.Parts.G6322K0
import EPI.FiveData.Parts.G6322K1
import EPI.FiveData.Parts.G6322K2
import EPI.FiveData.Parts.G6322K3
import EPI.FiveData.Parts.G6322K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6322, 6328, 6334, 6340]. -/
namespace EPI.Roster.Five.G6322
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6322 : CheckedAt 6322 :=
  pass 6322 19992 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6322 K2.m6322 K3.m6322 K4.m6322 K0.m6322

theorem pass6328 : CheckedAt 6328 :=
  pass 6328 20011 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6328 K0.m6328 K1.m6328 K2.m6328 K3.m6328

theorem pass6334 : CheckedAt 6334 :=
  pass 6334 20030 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6334 K3.m6334 K4.m6334 K0.m6334 K1.m6334

theorem pass6340 : CheckedAt 6340 :=
  pass 6340 20049 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6340 K1.m6340 K2.m6340 K3.m6340 K4.m6340

theorem verified : Checked [6322, 6328, 6334, 6340] :=
  (Checked.cons pass6322 (Checked.cons pass6328 (Checked.cons pass6334 (Checked.cons pass6340 Checked.nil))))

end
end EPI.Roster.Five.G6322
