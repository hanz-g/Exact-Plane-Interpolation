import EPI.FiveData.Parts.G7142K0
import EPI.FiveData.Parts.G7142K1
import EPI.FiveData.Parts.G7142K2
import EPI.FiveData.Parts.G7142K3
import EPI.FiveData.Parts.G7142K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [7142, 7148, 7154, 7160, 7166]. -/
namespace EPI.Roster.Five.G7142
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass7142 : CheckedAt 7142 :=
  pass 7142 22585 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m7142 K4.m7142 K0.m7142 K1.m7142 K2.m7142

theorem pass7148 : CheckedAt 7148 :=
  pass 7148 22604 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m7148 K2.m7148 K3.m7148 K4.m7148 K0.m7148

theorem pass7154 : CheckedAt 7154 :=
  pass 7154 22623 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m7154 K0.m7154 K1.m7154 K2.m7154 K3.m7154

theorem pass7160 : CheckedAt 7160 :=
  pass 7160 22642 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m7160 K3.m7160 K4.m7160 K0.m7160 K1.m7160

theorem pass7166 : CheckedAt 7166 :=
  pass 7166 22661 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m7166 K1.m7166 K2.m7166 K3.m7166 K4.m7166

theorem verified : Checked [7142, 7148, 7154, 7160, 7166] :=
  (Checked.cons pass7142 (Checked.cons pass7148 (Checked.cons pass7154 (Checked.cons pass7160 (Checked.cons pass7166 Checked.nil)))))

end
end EPI.Roster.Five.G7142
