import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! Reflection of smoothness and integrality for the actual Cartesian
field extension of a smooth integral scheme. No countable
model existence is assumed. The source of the given Cartesian square
is the original smooth integral surface, and the model is its literal
other corner. -/
namespace BiranII.NativeSmoothIntegralFieldModel
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_smooth_integral_field_model
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {Y₀ Y : Scheme.{u}} (π₀ : Y₀ ⟶ Spec (.of k))
    (π : Y ⟶ Spec (.of K)) [Smooth π] [IsIntegral Y]
    (a : Y ⟶ Y₀)
    (H : IsPullback a π π₀ (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    Smooth π₀ ∧ IsIntegral Y₀ ∧ Surjective a ∧
      topologicalKrullDim Y = topologicalKrullDim Y₀ := by
  let b : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ : Surjective b := inferInstance
  let _ : QuasiCompact b := inferInstance
  let _ : Flat b := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k K))
  have hCover : (@Surjective ⊓ @Flat ⊓ @QuasiCompact :
      MorphismProperty Scheme.{u}) b :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hSmooth : Smooth π₀ :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      H.flip hCover ‹Smooth π›
  let _ : Smooth π₀ := hSmooth
  let _ : Surjective a :=
    MorphismProperty.of_isPullback H.flip (inferInstance : Surjective b)
  let _ : ConnectedSpace Y₀ := a.surjective.connectedSpace a.continuous
  let _ : IsLocallyNoetherian Y₀ := LocallyOfFiniteType.isLocallyNoetherian π₀
  let _ : ∀ x : Y₀, IsRegularLocalRing (Y₀.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth π₀
  exact ⟨hSmooth, TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk Y₀,
    inferInstance, TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isPullback_Spec_map_of_field H⟩

end
end BiranII.NativeSmoothIntegralFieldModel
