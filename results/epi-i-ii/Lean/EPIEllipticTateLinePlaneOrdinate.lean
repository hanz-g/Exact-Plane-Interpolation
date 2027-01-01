import EPIEllipticTateLinePlaneDouble

/-! The cubic forces the ordinate to be a unit at the origin. If it vanished, the cube of the abscissa would vanish to fourth order. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} (hq : ‖(q : K)‖ < 1)

variable [IsUltrametricDist K] [CharZero K] {p : Kˣ}
open PowerSeries
local notation "P₀" => PowerSeries K
open scoped Pointwise
variable {hq} (r : PlaneCoordinates q hq)
open EPI.Elliptic.MarkedChart


omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
theorem ordinate_unit {x y z a b : P₀} (hx : AtOrder 1 x) (hz : AtOrder 3 z)
    (h : y^2*z+x*y*z=x^3+a*x*z^2+b*z^3) : IsUnit y := by
  by_contra g
  have hy : X ∣ y := X_dvd_iff.mpr (not_ne_iff.mp fun t =>
    g (isUnit_iff_constantCoeff.mpr t.isUnit))
  have l : ¬X^4 ∣ x^3 := by
    rw [pow_succ x,pow_two]
    exact ((hx.mul hx).mul hx).strict
  apply l
  rw [show x^3 = (y*y + x*y - a*x*z - b*z^2)*z from by linear_combination -h]
  rw [show 4 = 1+3 from rfl,pow_add,pow_one]
  have v := hz.positive (by decide)
  exact mul_dvd_mul (dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hy _)
    (dvd_mul_of_dvd_right hy _)) (dvd_mul_of_dvd_right v _))
    (dvd_mul_of_dvd_right (v.trans (dvd_pow_self z (by decide))) _)) hz.dvd

theorem PlaneCoordinates.y_order :
    AtOrder 0 (readTheta hq 1 _ (by decide) r.y) :=
  order_zero.mpr (ordinate_unit r.x_order r.z_order (r.equation_jet 1))

end
end EPI.Elliptic.TateLine
