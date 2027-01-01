import EPIEllipticTateLineSmallSpaces

/-! An inclusion of jet spaces is equivalent to the test on ordinary sections over the original field. This also allows changes of algebraic frame before extension. -/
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

theorem window_le_iff (f : W →ₗ[K] PowerSeries K) (φ : PowerSeries S →ₐ[S] PowerSeries S)
    (t : PowerSeries S) (Z : Submodule S (JetRing S r)) :
    ProductTest.window S r φ t (LinearMap.range f) ≤ Z ↔
      ∀ x, project S r (t * φ (PowerSeries.map (algebraMap K S) (f x))) ∈ Z := by
  refine ⟨fun h x => h (window_member S f φ t x),fun h => ?_⟩
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact h x

theorem window_change {Y : Type*} [AddCommGroup Y] [Module K Y]
    (f : W →ₗ[K] PowerSeries K) (g : Y →ₗ[K] PowerSeries K)
    (a : PowerSeries K) (j : ∀ x, ∃ y, g y = a * f x) :
    ProductTest.window S r φ (t * φ (PowerSeries.map (algebraMap K S) a)) (LinearMap.range f) ≤
      ProductTest.window S r φ t (LinearMap.range g) := by
  apply (window_le_iff ..).mpr
  intro x
  obtain ⟨y,k⟩ := j x
  have m := window_member S (r:=r) g φ t y
  rw [k,map_mul (PowerSeries.map (algebraMap K S)),map_mul φ,← mul_assoc] at m
  exact m

end
end EPI.Elliptic.MarkedChart
