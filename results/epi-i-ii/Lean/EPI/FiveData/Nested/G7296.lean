import EPI.FiveData.Parts.G7296K0
import EPI.FiveData.Parts.G7296K1
import EPI.FiveData.Parts.G7296K2
import EPI.FiveData.Parts.G7296K3
import EPI.FiveData.Parts.G7296K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7296, 7302, 7308, 7314]. -/
namespace EPI.Roster.Five.G7296
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7296 : CheckedAt 7296 :=
  pass 7296 23072 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7296 K2.m7296 K3.m7296 K4.m7296 K0.m7296

theorem pass7302 : CheckedAt 7302 :=
  pass 7302 23091 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7302 K0.m7302 K1.m7302 K2.m7302 K3.m7302

theorem pass7308 : CheckedAt 7308 :=
  pass 7308 23110 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7308 K3.m7308 K4.m7308 K0.m7308 K1.m7308

theorem pass7314 : CheckedAt 7314 :=
  pass 7314 23129 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7314 K1.m7314 K2.m7314 K3.m7314 K4.m7314

theorem verified : Checked [7296, 7302, 7308, 7314] :=
  (Checked.cons pass7296 (Checked.cons pass7302 (Checked.cons pass7308 (Checked.cons pass7314 Checked.nil))))

end
end EPI.Roster.Five.G7296
