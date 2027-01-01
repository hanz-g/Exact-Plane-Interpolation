import EPI.FiveData.Parts.G8165K0
import EPI.FiveData.Parts.G8165K1
import EPI.FiveData.Parts.G8165K2
import EPI.FiveData.Parts.G8165K3
import EPI.FiveData.Parts.G8165K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [8165, 8171, 8177, 8183]. -/
namespace EPI.Roster.Five.G8165
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass8165 : CheckedAt 8165 :=
  pass 8165 25820 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m8165 K2.m8165 K3.m8165 K4.m8165 K0.m8165

theorem pass8171 : CheckedAt 8171 :=
  pass 8171 25839 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m8171 K0.m8171 K1.m8171 K2.m8171 K3.m8171

theorem pass8177 : CheckedAt 8177 :=
  pass 8177 25858 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m8177 K3.m8177 K4.m8177 K0.m8177 K1.m8177

theorem pass8183 : CheckedAt 8183 :=
  pass 8183 25877 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8183 K1.m8183 K2.m8183 K3.m8183 K4.m8183

theorem verified : Checked [8165, 8171, 8177, 8183] :=
  (Checked.cons pass8165 (Checked.cons pass8171 (Checked.cons pass8177 (Checked.cons pass8183 Checked.nil))))

end
end EPI.Roster.Five.G8165
