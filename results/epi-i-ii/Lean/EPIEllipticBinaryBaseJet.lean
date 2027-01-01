import EPIEllipticBinaryHomogenize

/-! Matching at finite height on the base implies the full framed rectangle, without computing any fibre series. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
local notation "B₀" => PowerSeries S
variable {r u v : PowerSeries S}
variable {ξ : PowerSeries K}
variable {x y : Rows S n}


def Truncated (d : ℕ) (r u v : B₀) (x y : Rows S n) : Prop :=
  Polynomial.C (X^d) ∣ plain y - aligned r u v x

theorem jet_match [CharZero K] (p : 0 < t) {d : ℕ}
    (m : Truncated d r u v x y) (ξ : P₀) :
    AgreeThrough d (render ξ t n y)
      (pullFrame n (frameScale r ξ t n) (relative u v ξ t) x) := by
  let F := put (liftTo S (ratio ξ t))
  have a := map_dvd F m
  rw [map_sub,show F (Polynomial.C (X^d)) = C (X^d) from put_C _ _] at a
  have b := dvd_mul_of_dvd_right a (liftTo S (theta ξ t 0) ^ n)
  unfold F at b
  rw [mul_sub,restore p,scaled] at b
  intro i k l
  rw [render_coeff,pullFrame_coeff,← sub_eq_zero,← map_sub,← map_sub]
  apply X_pow_dvd_iff.mp _ k l
  obtain ⟨z,h⟩ := b
  rw [h,coeff_C_mul]
  exact dvd_mul_right _ _

end
end EPI.Elliptic.Binary
