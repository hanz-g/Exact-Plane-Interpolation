import EPIEllipticMarkedChartPropagate

/-! Use all coefficients after extending scalars. A comparison over a common field can use any initial pointed parameter and a nonvanishing frame. -/
namespace EPI.Elliptic.MarkedChart
noncomputable section
set_option autoImplicit false
open Module LinearMap PowerSeries ProductTest
open scoped Pointwise
variable {S : Type*} [Field S]
variable {A B U V : Submodule S (PowerSeries S)} {a b x y : PowerSeries S} {d e : ℕ}
variable {σ : PowerSeries S ≃ₐ[S] PowerSeries S} {t z a' b' : PowerSeries S}
variable {C D : Submodule S (PowerSeries S)}
variable {K : Type*} [Field K] [Algebra K S] {r : ℕ}
    {W : Type*} [AddCommGroup W] [Module K W] {φ : PowerSeries S →ₐ[S] PowerSeries S}
    {R T Z : Submodule K (PowerSeries K)}

open TateLine

def chart (φ : PowerSeries S →ₐ[S] PowerSeries S) (t : PowerSeries S)
    (R : Submodule K (PowerSeries K)) : Submodule S (PowerSeries S) :=
  (extendedLine S R).map ((LinearMap.mul S _ t).comp φ.toLinearMap)

theorem chart_member : x ∈ chart φ t R ↔ ∃ a ∈ extendedLine S R, t * φ a = x :=
  Iff.rfl

theorem chart_slice (r : ℕ) (φ : PowerSeries S →ₐ[S] PowerSeries S) (t : PowerSeries S)
    (R : Submodule K (PowerSeries K)) :
    (chart φ t R).map (project S r).toLinearMap = ProductTest.window S r φ t R := by
  rw [chart,← Submodule.map_comp,ProductTest.window]

theorem chart_mul (l : R * T ≤ Z) (φ : PowerSeries S →ₐ[S] PowerSeries S) (t z : PowerSeries S) :
    chart φ t R * chart φ z T ≤ chart φ (t*z) Z := by
  apply Submodule.mul_le.mpr
  intro x hx y hy
  obtain ⟨a,h,rfl⟩ := chart_member.mp hx
  obtain ⟨b,k,rfl⟩ := chart_member.mp hy
  have m := Submodule.mul_mem_mul h k
  rw [← extend_product] at m
  exact chart_member.mpr ⟨a*b,extend_mono S l m,by rw [map_mul,mul_mul_mul_comm]⟩

end
end EPI.Elliptic.MarkedChart
