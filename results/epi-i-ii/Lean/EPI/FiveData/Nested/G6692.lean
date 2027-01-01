import EPI.FiveData.Parts.G6692K0
import EPI.FiveData.Parts.G6692K1
import EPI.FiveData.Parts.G6692K2
import EPI.FiveData.Parts.G6692K3
import EPI.FiveData.Parts.G6692K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6692, 6698, 6704, 6710, 6716]. -/
namespace EPI.Roster.Five.G6692
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6692 : CheckedAt 6692 :=
  pass 6692 21162 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6692 K4.m6692 K0.m6692 K1.m6692 K2.m6692

theorem pass6698 : CheckedAt 6698 :=
  pass 6698 21181 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6698 K2.m6698 K3.m6698 K4.m6698 K0.m6698

theorem pass6704 : CheckedAt 6704 :=
  pass 6704 21200 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6704 K0.m6704 K1.m6704 K2.m6704 K3.m6704

theorem pass6710 : CheckedAt 6710 :=
  pass 6710 21219 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6710 K3.m6710 K4.m6710 K0.m6710 K1.m6710

theorem pass6716 : CheckedAt 6716 :=
  pass 6716 21238 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6716 K1.m6716 K2.m6716 K3.m6716 K4.m6716

theorem verified : Checked [6692, 6698, 6704, 6710, 6716] :=
  (Checked.cons pass6692 (Checked.cons pass6698 (Checked.cons pass6704 (Checked.cons pass6710 (Checked.cons pass6716 Checked.nil)))))

end
end EPI.Roster.Five.G6692
