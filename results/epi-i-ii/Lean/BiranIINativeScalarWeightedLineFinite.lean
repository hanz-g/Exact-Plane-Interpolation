import BiranIINativeFiniteFramedGlobalScalarSections
import BiranIINativeWeightedLineKernel
import Mathlib.RingTheory.TensorProduct.Finite

/-! Genuine finiteness of the actual weighted interpolation sections on
every actual Cartesian extension of the original surface. The actual
field-base-change Γ equivalence and the literal weighted line injection
supply finiteness; zero finrank is not used as a surrogate. -/
namespace BiranII.NativeScalarWeightedLineFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open BiranII.NativeFiniteFramedGlobalScalarSections BiranII.NativeWeightedLineKernel
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u v
theorem actual_native_scalar_weighted_line_finite
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of F))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    (D₀ : X.Modules) (hD₀ : HasNativeCofinalFrames D₀) [Module.Finite k Γ(D₀,⊤)]
    {I : Type v} (s : Finset I) (J : I → Y.IdealSheafData) (w : I → ℕ)
    (hd : Pairwise (fun i j => Disjoint ((J i).support : Set ↥Y) ((J j).support : Set ↥Y))) :
    let Q := (Scheme.Modules.pullback g).obj D₀
    let K : Y.IdealSheafData := ∏ a ∈ s, (J a)^w a
    let L := siteTensor Q K.sheaf
    Module.Finite F Γ(L,⊤) := by
  intro Q K L
  obtain ⟨eS,_⟩ := actual_native_finite_framed_global_scalar_sections g D₀ hD₀ H
  let _ : Module.Finite F (F ⊗[k] Γ(D₀,⊤)) := inferInstance
  let _ : Module.Finite F Γ(Q,⊤) := Module.Finite.equiv eS
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames g D₀ hD₀
  obtain ⟨eL,_⟩ := actual_native_finite_weighted_line_kernel F s J w K rfl hd Q hQ
  let f : Γ(L,⊤) →ₗ[F] Γ(Q,⊤) :=
    (LinearMap.ker (nativeGroundWeightedTupleEval F s J w Q)).subtype.comp eL.toLinearMap
  exact Module.Finite.of_injective f (Subtype.val_injective.comp eL.injective)
end
end BiranII.NativeScalarWeightedLineFinite
