import EPIEllipticBinaryTwoColumns

/-! Translation by a half-period exchanges the even and odd primitive sections. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}


theorem gaussian (t : ℕ) (d : ℤ) :
    includePS K (X ^ (t*d.natAbs^2)) = (parameter K).val ^ ((t:ℤ)*d^2) := by
  rw [map_pow]
  change (parameter K).val ^ (t*d.natAbs^2) = _
  rw [← zpow_natCast,Nat.cast_mul,Nat.cast_pow,Int.natCast_natAbs,sq_abs]

theorem exchange (t : ℕ) (a : ℤ) :
    Slide t 1 (atom K t a) (atom K t (1-a)) := by
  intro d
  have h : Even (d+(1:ℕ)-(1-a)) ↔ Even (d-a) := by simp only [Int.even_iff]; omega
  simp only [atom,h]
  split
  · rw [gaussian,gaussian,← zpow_add₀ (Units.ne_zero (parameter K))]
    push_cast
    ring_nf
  rw [map_zero,mul_zero]

end
end EPI.Elliptic.Binary
