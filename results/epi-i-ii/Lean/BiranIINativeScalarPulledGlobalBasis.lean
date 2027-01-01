import BiranIINativeFiniteFramedGlobalScalarSections
import BiranIINativeSelectedPulledMarkedCoefficient
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! A fixed finite basis of the actual original H⁰(D₀) becomes a
basis of the actual pulled native line, on the same scalar Cartesian
fibre. Its readback is exactly the scalar-linear sum used by the
native marked closed evaluation, not a chosen unrelated basis. -/
namespace BiranII.NativeScalarPulledGlobalBasis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualNativePullbackSections
open BiranII.NativeFiniteFramedGlobalScalarSections BiranII.NativeSelectedPulledMarkedCoefficient
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_scalar_pulled_global_basis
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of L))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g : Y ⟶ X) (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (H : IsPullback g (Y ↘ Spec (CommRingCat.of L)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    {J : Type u} [Fintype J] (b : Module.Basis J k Γ(M,⊤)) :
    ∃ E : (J → L) ≃ₗ[L] Γ((Scheme.Modules.pullback g).obj M,⊤),
      ∀ c : J → L, E c = nativeScalarPulledSectionSum g M (fun j => b j) c := by
  obtain ⟨e,he⟩ := actual_native_finite_framed_global_scalar_sections g M hM H
  let q : Module.Basis J L Γ((Scheme.Modules.pullback g).obj M,⊤) := (b.baseChange L).map e
  refine ⟨q.equivFun.symm,?_⟩
  intro c
  rw [Module.Basis.equivFun_symm_apply]
  unfold nativeScalarPulledSectionSum
  refine Finset.sum_congr rfl fun j _ => ?_
  let pulled : Γ((Scheme.Modules.pullback g).obj M,⊤) :=
    actualNativePullSection g M ⊤ (b j)
  have hq : q j = pulled := by
    change e (b.baseChange L j) = pulled
    rw [Module.Basis.baseChange_apply]
    exact (he 1 (b j)).trans (one_smul L pulled)
  have hscalar : c j • pulled =
      (Y.baseRingToStructurePresheaf L).app (Opposite.op (⊤ : Y.Opens)) (c j) • pulled := by
    rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul L Y
      ((Scheme.Modules.pullback g).obj M)]
  exact (congrArg (fun z : Γ((Scheme.Modules.pullback g).obj M,⊤) => c j • z) hq).trans hscalar
end
end BiranII.NativeScalarPulledGlobalBasis
