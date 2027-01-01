import EPIEllipticBinaryLocalRatio

/-! A base series and an affine linear fibre change suffice. Both local parameters may be extended to a common overfield. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]
local notation "L₁" => PowerSeries (LaurentSeries K)
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
local notation "B₀" => PowerSeries S
local notation "B₁" => PowerSeries (PowerSeries S)
variable {r u v : PowerSeries S}


def liftTo (S : Type*) [Field S] [Algebra (LaurentSeries K) S] :
    L₁ →+* PowerSeries (PowerSeries S) :=
  PowerSeries.map (C.comp (algebraMap L₀ S))

def relative (u v : B₀) (ξ : P₀) (t : ℕ) : B₁ :=
  C u + C v * liftTo S (ratio ξ t)

def frameScale (r : B₀) (ξ : P₀) (t n : ℕ) : B₁ :=
  C r * liftTo S (theta ξ t 0) ^ n

structure Adapted (r u v : B₀) (ξ : P₀) (t : ℕ) : Prop where
  line : constantCoeff r ≠ 0
  direction : constantCoeff v ≠ 0
  zero : constantCoeff u + constantCoeff v *
    algebraMap L₀ S (constantCoeff (ratio ξ t)) = 0

omit [CharZero K] in
theorem lift_coeff (S : Type*) [Field S] [Algebra (LaurentSeries K) S] (x : L₁) (j : ℕ) :
    coeff j (liftTo S x) = C (algebraMap L₀ S (coeff j x)) := by
  rw [liftTo,coeff_map,RingHom.comp_apply]

omit [CharZero K] in
theorem lift_constant (S : Type*) [Field S] [Algebra (LaurentSeries K) S] (x : L₁) :
    constantCoeff (constantCoeff (liftTo S x)) = algebraMap L₀ S (constantCoeff x) := by
  rw [← coeff_zero_eq_constantCoeff_apply (liftTo S x), lift_coeff,constantCoeff_C,
    coeff_zero_eq_constantCoeff]

end
end EPI.Elliptic.Binary
