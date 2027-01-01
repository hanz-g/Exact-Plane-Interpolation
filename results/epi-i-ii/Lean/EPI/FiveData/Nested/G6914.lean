import EPI.FiveData.Parts.G6914K0
import EPI.FiveData.Parts.G6914K1
import EPI.FiveData.Parts.G6914K2
import EPI.FiveData.Parts.G6914K3
import EPI.FiveData.Parts.G6914K4
import EPI.WideCheck
import EPI.StripCertificate

/-! Nested exponents for m in [6914, 6920, 6926, 6932, 6938, 6944]. -/
namespace EPI.Roster.Five.G6914
open EPI.Sextic
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem pass6914 : CheckedAt 6914 :=
  pass 6914 21864 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6914 K1.m6914 K2.m6914 K3.m6914 K4.m6914

theorem pass6920 : CheckedAt 6920 :=
  pass 6920 21883 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K3.m6920 K4.m6920 K0.m6920 K1.m6920 K2.m6920

theorem pass6926 : CheckedAt 6926 :=
  pass 6926 21902 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K1.m6926 K2.m6926 K3.m6926 K4.m6926 K0.m6926

theorem pass6932 : CheckedAt 6932 :=
  pass 6932 21921 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K4.m6932 K0.m6932 K1.m6932 K2.m6932 K3.m6932

theorem pass6938 : CheckedAt 6938 :=
  pass 6938 21940 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K2.m6938 K3.m6938 K4.m6938 K0.m6938 K1.m6938

theorem pass6944 : CheckedAt 6944 :=
  pass 6944 21959 (by unfold Strip; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K0.m6944 K1.m6944 K2.m6944 K3.m6944 K4.m6944

theorem verified : Checked [6914, 6920, 6926, 6932, 6938, 6944] :=
  (Checked.cons pass6914 (Checked.cons pass6920 (Checked.cons pass6926 (Checked.cons pass6932 (Checked.cons pass6938 (Checked.cons pass6944 Checked.nil))))))

end
end EPI.Roster.Five.G6914
