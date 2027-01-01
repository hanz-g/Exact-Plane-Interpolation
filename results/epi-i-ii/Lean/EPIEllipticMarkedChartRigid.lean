import EPIEllipticMarkedChartCubics

/-! The omitted monomial has linear coefficient a unit. The defect therefore divides itself with a gain of one order, so it is zero. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}
variable (f : Flex A B)

theorem no_defect (h : X*z ∣ z) : z = 0 := by
  by_contra hz
  rw [mul_comm,← mul_one z] at h
  have t : X ∣ (1 : PowerSeries S) := by
    apply (mul_dvd_mul_iff_left hz).mp
    simpa only [mul_one] using h
  have u := X_dvd_iff.mp t
  simp at u

theorem Flex.exact (g : σ f.x = t*f.u) (k : σ f.y = t*f.v)
    (m : A*A*A ≤ U) (n : B*B*B ≤ V) (r : finrank S V = 9) (p : SeparatedAt U) :
    σ f.z = t*f.w := by
  let l := σ f.z - t*f.w
  have h := f.cubes g k (dvd_refl l) m n r
  have q := (((f.base.mul f.base).mul f.flex).widen m n).rigid p h
  rw [map_mul,map_mul,show t*t*t*(f.u*f.u*f.w) = σ f.x * σ f.x * (t*f.w) by rw [g];ring,
    ← mul_sub] at q
  have w := (f.base.unit (order_zero.mp f.o)).map σ
  exact sub_eq_zero.mp (no_defect ((w.mul w).dvd_mul_left.mp q))

end
end EPI.Elliptic.MarkedChart
