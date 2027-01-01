import EPIEllipticBinaryJetSeparation

/-! The span of the original generators is exactly the image after extending scalars. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct

theorem extended_range {k : Type*} [Field k] {T : Type*} [Field T] [Algebra k T]
    {V : Type*} [AddCommGroup V] [Module k V] (F : V →ₗ[k] Rows k n) :
    range (extendRows T F) =
      Submodule.span T (Set.range fun x => overRows T (F x)) := by
  have law (r : T) (x : V) :
      extendRows T F (r ⊗ₜ[k] x) = r • overRows T (F x) := funext (extendRows_tmul F r x)
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
      rw [law]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))
    | add x y a b => rw [map_add];exact Submodule.add_mem _ a b
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact ⟨1 ⊗ₜ[k] x,by rw [law,one_smul]⟩

end
end EPI.Elliptic.Binary
