import EPIPaperISexticOriginalCobleDVRSecondGenericProjectionIso
import EPIPaperISexticOriginalCobleDVRSecondGenericFieldScalars

/-! The genuine first-to-second generic open comparison is over the
same fraction field, not merely an abstract scheme isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPI.ActualSpecGlobalScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev V := originalCobleDVRFirstGenericOpen K v
private abbrev U := originalCobleDVRSecondGenericOpen K v
private abbrev p := originalCobleDVRFirstCoefficientProjection K v
private abbrev P := originalCobleDVRSecondCoefficientProjection K v
private abbrev g := originalCobleDVRSecondActualGenericProjection K v
private abbrev a := originalCobleDVRFractionArrow K

theorem original_coble_actual_second_generic_projection_over_fraction_field :
    g K v ≫ originalCobleDVRFirstGenericCoefficient K v =
      originalCobleDVRSecondGenericCoefficient K v := by
  let q := originalCobleDVRFirstGenericCoefficient K v
  let _ : IsLocalization.Away (PowerSeries.X : PowerSeries K) (FractionRing (PowerSeries K)) :=
    EPI.ActualPrincipalGenericFibre.powerSeries_fractionRing_isAway_X K
  let _ : IsOpenImmersion (a K) := IsOpenImmersion.of_isLocalization (PowerSeries.X : PowerSeries K)
  apply (cancel_mono (a K)).mp
  calc
    (g K v ≫ q) ≫ a K = g K v ≫ (q ≫ a K) := Category.assoc _ _ _
    _ = g K v ≫ ((V K v).ι ≫ p K v) :=
      congrArg (g K v ≫ ·) (original_coble_actual_first_generic_fibre_cartesian K v).w
    _ = (g K v ≫ (V K v).ι) ≫ p K v := (Category.assoc _ _ _).symm
    _ = ((U K v).ι ≫ originalCobleDVRSecondGlobalProjection K v) ≫ p K v :=
      congrArg (· ≫ p K v) (original_coble_actual_second_generic_projection_over_first K v)
    _ = (U K v).ι ≫ P K v := Category.assoc _ _ _
    _ = originalCobleDVRSecondGenericCoefficient K v ≫ a K :=
      (originalCobleDVRSecond_generic_fibre_cartesian K v).w.symm

abbrev originalCobleFirstGenericFieldScalars :
    FractionRing (PowerSeries K) →+* Γ((V K v).toScheme,⊤) :=
  coefficient (originalCobleDVRFirstGenericCoefficient K v)

theorem original_coble_actual_second_generic_pullback_scalar :
    (g K v).appTop.hom.comp (originalCobleFirstGenericFieldScalars K v) =
      originalCobleSecondGenericFieldScalars K v := by
  have h : (g K v).appTop.hom.comp (originalCobleFirstGenericFieldScalars K v) =
      coefficient (g K v ≫ originalCobleDVRFirstGenericCoefficient K v) :=
    RingHom.ext fun _ => rfl
  exact h.trans (congrArg
    (fun q : (U K v).toScheme ⟶ Spec (CommRingCat.of (FractionRing (PowerSeries K))) => coefficient q)
    (original_coble_actual_second_generic_projection_over_fraction_field K v))

end EPIPaperISexticProj.E0AlgebraicSpecialization
