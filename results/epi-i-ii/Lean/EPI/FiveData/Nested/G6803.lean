import EPI.FiveData.Parts.G6803K0
import EPI.FiveData.Parts.G6803K1
import EPI.FiveData.Parts.G6803K2
import EPI.FiveData.Parts.G6803K3
import EPI.FiveData.Parts.G6803K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6803, 6809, 6815]. -/
namespace EPI.Roster.Five.G6803
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6803 : CheckedAt 6803 :=
  pass 6803 21513 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6803 K0.m6803 K1.m6803 K2.m6803 K3.m6803

theorem pass6809 : CheckedAt 6809 :=
  pass 6809 21532 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6809 K3.m6809 K4.m6809 K0.m6809 K1.m6809

theorem pass6815 : CheckedAt 6815 :=
  pass 6815 21551 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6815 K1.m6815 K2.m6815 K3.m6815 K4.m6815

theorem verified : Checked [6803, 6809, 6815] :=
  (Checked.cons pass6803 (Checked.cons pass6809 (Checked.cons pass6815 Checked.nil)))

end
end EPI.Roster.Five.G6803
