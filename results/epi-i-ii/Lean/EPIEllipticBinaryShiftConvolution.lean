import EPIEllipticBinaryTranslation

/-! A degree n factor and a degree m factor give the degree n+m exchange, with no extra scalar. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}


theorem Slide.conv (s : Slide t n f F) (r : Slide t m g G)
    (p : Decay f) (q : Decay g) (P : Decay F) (Q : Decay G) :
    Slide t (n+m) (conv f g) (conv F G) := by
  intro d
  have e := ((Equiv.addRight (n:ℤ)).hasSum_iff).mpr
    (image_conv P Q (d+((n+m:ℕ):ℤ)))
  apply e.unique
  apply ((image_conv p q d).mul_left _).congr_fun
  intro i
  change includePS K (F (i+n)) * includePS K (G (d+((n+m:ℕ):ℤ)-(i+n))) = _
  rw [show d+((n+m:ℕ):ℤ)-(i+n) = d-i+m by omega,s i,r (d-i),mul_mul_mul_comm,
    ← zpow_add₀ (Units.ne_zero (parameter K))]
  push_cast
  congr 2
  ring

end
end EPI.Elliptic.Binary
