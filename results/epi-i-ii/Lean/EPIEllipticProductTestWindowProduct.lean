import EPIEllipticProductTestWindow

/-! It suffices to multiply ordinary global sections over the original field. Formal changes of variable, the scalar extension and the cutoff preserve this inclusion. -/
namespace EPI.Elliptic.ProductTest
noncomputable section
set_option autoImplicit false
open PowerSeries LinearMap Module TateLine
open scoped TensorProduct Classical Pointwise
variable {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {r : ℕ}
    {U W : Submodule K (PowerSeries K)}

variable (S : Type*) [Field S] [Algebra K S]

theorem extend_mono (h : U ≤ W) : extendedLine S U ≤ extendedLine S W :=
  Submodule.span_mono (Set.image_mono h)

theorem window_product {Z : Submodule K (PowerSeries K)}
    (φ : PowerSeries S →ₐ[S] PowerSeries S) {t u v : PowerSeries S}
    (h : U * W ≤ Z) (k : t*u = v) :
    window S r φ t U * window S r φ u W ≤ window S r φ v Z := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have m := Submodule.mul_mem_mul hx hy
  rw [← extend_product] at m
  refine ⟨x*y,extend_mono S h m,?_⟩
  change project S r (v * φ (x*y)) = project S r (t * φ x) * project S r (u * φ y)
  rw [← _root_.map_mul,← k,_root_.map_mul φ,mul_mul_mul_comm]

theorem window_member (F : V →ₗ[K] PowerSeries K)
    (φ : PowerSeries S →ₐ[S] PowerSeries S) (t : PowerSeries S) (x : V) :
    project S r (t * φ (PowerSeries.map (algebraMap K S) (F x))) ∈
      window S r φ t (LinearMap.range F) := by
  exact ⟨_,Submodule.subset_span ⟨_,LinearMap.mem_range_self F x,rfl⟩,rfl⟩

end
end EPI.Elliptic.ProductTest
