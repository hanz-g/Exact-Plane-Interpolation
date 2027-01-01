import EPIPaperIActualPowerSeriesProperTwoFibresIso
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-! A proper scheme over the power series ring which is one point on the closed and geometric generic fibres is the trait. The extension field is arbitrary. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open ActualSecondGeometry
universe u
attribute [local instance 2100] Field.toCommRing
variable {K L : Type u} [Field K] [Field L] [Algebra (FractionRing (PowerSeries K)) L]
    {Y Z X X₀ : Scheme.{u}}
local notation "R₀" => PowerSeries K
local notation "F" => FractionRing (PowerSeries K)
local notation "k₀" => Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))
local notation "a₀" => Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))))
local notation "b₀" => Spec.map (CommRingCat.ofHom (algebraMap (FractionRing (PowerSeries K)) L))
local notation "g₀" => Spec.map (CommRingCat.ofHom (RingHom.comp (algebraMap (FractionRing (PowerSeries K)) L)
  (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)))))

theorem proper_geometric_point (p : Z ⟶ Spec (.of R₀)) [IsProper p]
    {i : X₀ ⟶ Z} {u : X₀ ⟶ Spec (.of K)}
    {j : X ⟶ Z} {v : X ⟶ Spec (.of L)}
    (h₀ : IsPullback i u p k₀) (hη : IsPullback j v p g₀)
    [IsIso u] [IsIso v] : IsIso p := by
  have B : IsPullback j v p (b₀ ≫ a₀) := by
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact hη
  have w : j ≫ p = (v ≫ b₀) ≫ a₀ := B.w.trans (Category.assoc _ _ _).symm
  let l := pullback.lift j (v ≫ b₀) w
  have h : IsPullback (l ≫ pullback.fst p a₀) v p (b₀ ≫ a₀) := by
    rw [show l ≫ pullback.fst p a₀ = j from pullback.lift_fst _ _ _]
    exact B
  have H : IsPullback l v (pullback.snd p a₀) b₀ :=
    h.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback p a₀)
  have hf : Flat b₀ := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat F L))
  have hs : Surjective b₀ :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint L, Subsingleton.elim (α:=PrimeSpectrum F) _ _⟩⟩
  have : IsIso (pullback.snd p a₀) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) H.flip ⟨⟨hs,hf⟩,inferInstance⟩
        (inferInstance : IsIso v)
  exact actual_powerSeries_proper_two_fibre_iso p i u _ _ h₀ (IsPullback.of_hasPullback p a₀)

end
end EPI.Incidence.Coble.TwoWeights.Applications
