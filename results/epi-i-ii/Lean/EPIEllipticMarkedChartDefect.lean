import EPIEllipticMarkedChartLift

/-! A defect divisible by z gains one order when multiplying two positive-order sections. This will single out the linear term of the plane cubic without choosing its coefficients. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}

theorem defect_product {s : PowerSeries S} (h : z ∣ σ a - t*b) (k : z ∣ σ x - s*y) :
    z ∣ σ (a*x) - (t*s)*(b*y) := by
  rw [map_mul,show σ a * σ x - (t*s)*(b*y) =
    (σ a-t*b)*σ x + (t*b)*(σ x-s*y) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

theorem defect_gain {s : PowerSeries S} (h : z ∣ σ a - t*b) (k : z ∣ σ x - s*y)
    (u : X ∣ b) (v : X ∣ x) : X*z ∣ σ (a*x) - (t*s)*(b*y) := by
  have w := (Binary.image_variable σ).trans (map_dvd σ v)
  rw [map_mul,show σ a * σ x - (t*s)*(b*y) =
    σ x*(σ a-t*b) + (t*b)*(σ x-s*y) by ring]
  exact dvd_add (mul_dvd_mul w h) (mul_dvd_mul (dvd_mul_of_dvd_right u _) k)

theorem AtOrder.positive (h : AtOrder d a) (l : 0 < d) : X ∣ a :=
  (dvd_pow_self _ (by omega : d ≠ 0)).trans h.dvd

end
end EPI.Elliptic.MarkedChart
