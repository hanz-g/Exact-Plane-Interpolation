import EPI.FiveData.Parts.G6747K0
import EPI.FiveData.Parts.G6747K1
import EPI.FiveData.Parts.G6747K2
import EPI.FiveData.Parts.G6747K3
import EPI.FiveData.Parts.G6747K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6747, 6753]. -/
namespace EPI.Roster.Five.G6747
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6747 : CheckedAt 6747 :=
  pass 6747 21336 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6747 K3.m6747 K4.m6747 K0.m6747 K1.m6747

theorem pass6753 : CheckedAt 6753 :=
  pass 6753 21355 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6753 K1.m6753 K2.m6753 K3.m6753 K4.m6753

theorem verified : Checked [6747, 6753] :=
  (Checked.cons pass6747 (Checked.cons pass6753 Checked.nil))

end
end EPI.Roster.Five.G6747
