import EPI.FiveData.Parts.G7912K0
import EPI.FiveData.Parts.G7912K1
import EPI.FiveData.Parts.G7912K2
import EPI.FiveData.Parts.G7912K3
import EPI.FiveData.Parts.G7912K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7912, 7918, 7924, 7930]. -/
namespace EPI.Roster.Five.G7912
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7912 : CheckedAt 7912 :=
  pass 7912 25020 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7912 K2.m7912 K3.m7912 K4.m7912 K0.m7912

theorem pass7918 : CheckedAt 7918 :=
  pass 7918 25039 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7918 K0.m7918 K1.m7918 K2.m7918 K3.m7918

theorem pass7924 : CheckedAt 7924 :=
  pass 7924 25058 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7924 K3.m7924 K4.m7924 K0.m7924 K1.m7924

theorem pass7930 : CheckedAt 7930 :=
  pass 7930 25077 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7930 K1.m7930 K2.m7930 K3.m7930 K4.m7930

theorem verified : Checked [7912, 7918, 7924, 7930] :=
  (Checked.cons pass7912 (Checked.cons pass7918 (Checked.cons pass7924 (Checked.cons pass7930 Checked.nil))))

end
end EPI.Roster.Five.G7912
