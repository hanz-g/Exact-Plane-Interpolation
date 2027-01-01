import EPI.FiveData.Parts.G7444K0
import EPI.FiveData.Parts.G7444K1
import EPI.FiveData.Parts.G7444K2
import EPI.FiveData.Parts.G7444K3
import EPI.FiveData.Parts.G7444K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7444, 7450, 7456, 7462]. -/
namespace EPI.Roster.Five.G7444
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7444 : CheckedAt 7444 :=
  pass 7444 23540 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7444 K2.m7444 K3.m7444 K4.m7444 K0.m7444

theorem pass7450 : CheckedAt 7450 :=
  pass 7450 23559 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7450 K0.m7450 K1.m7450 K2.m7450 K3.m7450

theorem pass7456 : CheckedAt 7456 :=
  pass 7456 23578 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7456 K3.m7456 K4.m7456 K0.m7456 K1.m7456

theorem pass7462 : CheckedAt 7462 :=
  pass 7462 23597 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7462 K1.m7462 K2.m7462 K3.m7462 K4.m7462

theorem verified : Checked [7444, 7450, 7456, 7462] :=
  (Checked.cons pass7444 (Checked.cons pass7450 (Checked.cons pass7456 (Checked.cons pass7462 Checked.nil))))

end
end EPI.Roster.Five.G7444
