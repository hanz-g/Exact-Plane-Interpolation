import EPI.FiveData.Parts.G8060K0
import EPI.FiveData.Parts.G8060K1
import EPI.FiveData.Parts.G8060K2
import EPI.FiveData.Parts.G8060K3
import EPI.FiveData.Parts.G8060K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [8060, 8066, 8072, 8078, 8084]. -/
namespace EPI.Roster.Five.G8060
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass8060 : CheckedAt 8060 :=
  pass 8060 25488 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m8060 K4.m8060 K0.m8060 K1.m8060 K2.m8060

theorem pass8066 : CheckedAt 8066 :=
  pass 8066 25507 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m8066 K2.m8066 K3.m8066 K4.m8066 K0.m8066

theorem pass8072 : CheckedAt 8072 :=
  pass 8072 25526 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m8072 K0.m8072 K1.m8072 K2.m8072 K3.m8072

theorem pass8078 : CheckedAt 8078 :=
  pass 8078 25545 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m8078 K3.m8078 K4.m8078 K0.m8078 K1.m8078

theorem pass8084 : CheckedAt 8084 :=
  pass 8084 25564 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m8084 K1.m8084 K2.m8084 K3.m8084 K4.m8084

theorem verified : Checked [8060, 8066, 8072, 8078, 8084] :=
  (Checked.cons pass8060 (Checked.cons pass8066 (Checked.cons pass8072 (Checked.cons pass8078 (Checked.cons pass8084 Checked.nil)))))

end
end EPI.Roster.Five.G8060
