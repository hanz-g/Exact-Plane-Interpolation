import EPIPaperISexticOriginalCobleDVRFirstSecondGenericFieldComparison
import EPIPaperISexticOriginalCobleDVRSecondGenericTargetInclusionIso
import EPIPaperISexticOriginalCobleDVRSecondExtendingHomGenericLinear
import EPIActualNativePullbackHomIsoInjection
import EPIActualNativeHomLinearIsoConjugation

/-! On the genuine generic second family the -qW insertion is an
isomorphism. The first family Hom injects into exactly the previously
bounded second family Hom over the same fraction-field scalar. -/
noncomputable section
namespace EPI.ActualNativeHomScalar
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

def actualNativePullbackRestrictOfSquare
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens) (V : Y.Opens)
    (g : U.toScheme ⟶ V.toScheme) (h : g ≫ V.ι=U.ι ≫ f) (M : Y.Modules) :
    (pullback g).obj (M.restrict V.ι) ≅ ((pullback f).obj M).restrict U.ι :=
  (pullback g).mapIso ((restrictFunctorIsoPullback V.ι).app M) ≪≫
    (pullbackComp g V.ι).app M ≪≫ (pullbackCongr h).app M ≪≫
    ((pullbackComp U.ι f).app M).symm ≪≫
    ((restrictFunctorIsoPullback U.ι).app ((pullback f).obj M)).symm

end EPI.ActualNativeHomScalar

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev U := originalCobleDVRSecondGenericOpen K v
private abbrev V := originalCobleDVRFirstGenericOpen K v
private abbrev f := originalCobleDVRSecondGlobalProjection K v
private abbrev g := originalCobleDVRSecondActualGenericProjection K v
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev A₁ (t : ℕ) := ((J K v)^t).sheaf.restrict (V K v).ι
private abbrev B₁ (d q : ℕ) := (originalCobleDVRFirstMarkedPlaneTwist K v d (2*q)).restrict (V K v).ι
private abbrev A₂ (t : ℕ) := (originalCobleDVRSecondExtendingSource K v t).restrict (U K v).ι
private abbrev B₂ (d q : ℕ) := (originalCobleDVRSecondExtendingTarget K v d q).restrict (U K v).ι
private abbrev a := originalCobleFirstGenericFieldScalars K v
private abbrev b := originalCobleSecondGenericFieldScalars K v

def originalCobleDVRSecondGenericSourceIso (t : ℕ) :
    (pullback (g K v)).obj (A₁ K v t) ≅ A₂ K v t :=
  actualNativePullbackRestrictOfSquare (f K v) (U K v) (V K v) (g K v)
    (original_coble_actual_second_generic_projection_over_first K v) ((J K v)^t).sheaf

def originalCobleDVRSecondGenericTargetIso (d q : ℕ) :
    (pullback (g K v)).obj (B₁ K v d q) ≅ B₂ K v d q := by
  let m := (restrictFunctor (U K v).ι).map (originalCobleDVRSecondExtendingTargetInclusion K v d q)
  let _ : IsIso m := original_coble_actual_extending_target_generic_inclusion_isIso K v d q
  exact actualNativePullbackRestrictOfSquare (f K v) (U K v) (V K v) (g K v)
    (original_coble_actual_second_generic_projection_over_first K v)
    (originalCobleDVRFirstMarkedPlaneTwist K v d (2*q)) ≪≫ (asIso m).symm

abbrev originalCobleFirstGenericMarkedHomModule (d q t : ℕ) :
    Module (L K) (A₁ K v t ⟶ B₁ K v d q) :=
  actualNativeHomModule (a K v) (A₁ K v t) (B₁ K v d q)

theorem original_coble_actual_first_generic_Hom_injects_into_extending_generic (d q t : ℕ) :
    letI := originalCobleFirstGenericMarkedHomModule K v d q t
    letI := originalCobleExtendingGenericFractionModule K v d q t
    ∃ k : (A₁ K v t ⟶ B₁ K v d q) →ₗ[L K] (A₂ K v t ⟶ B₂ K v d q),
      Function.Injective k := by
  let _ := originalCobleFirstGenericMarkedHomModule K v d q t
  let _ := originalCobleExtendingGenericFractionModule K v d q t
  let G := pullback (g K v)
  let _ : Module (L K) (G.obj (A₁ K v t) ⟶ G.obj (B₁ K v d q)) :=
    actualNativeHomModule (b K v) (G.obj (A₁ K v t)) (G.obj (B₁ K v d q))
  let _ : IsIso (g K v) := original_coble_actual_second_generic_projection_isIso K v
  let e := actualNativeHomPullbackLinear (M := A₁ K v t) (N := B₁ K v d q)
    (g K v) (a K v) (b K v) (original_coble_actual_second_generic_pullback_scalar K v)
  let h : (G.obj (A₁ K v t) ⟶ G.obj (B₁ K v d q)) ≃ₗ[L K] (A₂ K v t ⟶ B₂ K v d q) :=
    actualNativeHomLinearIsoConjugation (b K v)
      (originalCobleDVRSecondGenericSourceIso K v t).symm
      (originalCobleDVRSecondGenericTargetIso K v d q)
  refine ⟨h.toLinearMap.comp e, h.injective.comp ?_⟩
  exact actual_native_pullback_Hom_linear_injective_of_iso (M := A₁ K v t) (N := B₁ K v d q)
    (g K v) (a K v) (b K v) (original_coble_actual_second_generic_pullback_scalar K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
