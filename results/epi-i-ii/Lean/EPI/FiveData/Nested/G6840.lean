import EPI.FiveData.Parts.G6840K0
import EPI.FiveData.Parts.G6840K1
import EPI.FiveData.Parts.G6840K2
import EPI.FiveData.Parts.G6840K3
import EPI.FiveData.Parts.G6840K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6840, 6846, 6852, 6858, 6864, 6870]. -/
namespace EPI.Roster.Five.G6840
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6840 : CheckedAt 6840 :=
  pass 6840 21630 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6840 K1.m6840 K2.m6840 K3.m6840 K4.m6840

theorem pass6846 : CheckedAt 6846 :=
  pass 6846 21649 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6846 K4.m6846 K0.m6846 K1.m6846 K2.m6846

theorem pass6852 : CheckedAt 6852 :=
  pass 6852 21668 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6852 K2.m6852 K3.m6852 K4.m6852 K0.m6852

theorem pass6858 : CheckedAt 6858 :=
  pass 6858 21687 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6858 K0.m6858 K1.m6858 K2.m6858 K3.m6858

theorem pass6864 : CheckedAt 6864 :=
  pass 6864 21706 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6864 K3.m6864 K4.m6864 K0.m6864 K1.m6864

theorem pass6870 : CheckedAt 6870 :=
  pass 6870 21725 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6870 K1.m6870 K2.m6870 K3.m6870 K4.m6870

theorem verified : Checked [6840, 6846, 6852, 6858, 6864, 6870] :=
  (Checked.cons pass6840 (Checked.cons pass6846 (Checked.cons pass6852 (Checked.cons pass6858 (Checked.cons pass6864 (Checked.cons pass6870 Checked.nil))))))

end
end EPI.Roster.Five.G6840
