import EPIPaperISexticOriginalCobleDVRSecondGenericFibre

/-! The first actual family over the common original fraction field.
This is the literal D(τ) of the same original first glued scheme;
its Cartesian coefficient arrow does not depend on the π₂ proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev r := originalCobleDVRFirstCoefficientProjection K v
abbrev originalCobleDVRFirstGlobalParameter : Γ(F K v,⊤) :=
  (r K v).appTop ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv PowerSeries.X)
abbrev originalCobleDVRFirstGenericOpen : (F K v).Opens :=
  (F K v).basicOpen (originalCobleDVRFirstGlobalParameter K v)

private abbrev V := originalCobleDVRFirstGenericOpen K v
private abbrev p := originalCobleDVRFirstCoefficientProjection K v
private abbrev a := originalCobleDVRFractionArrow K

private theorem exists_first_generic_coefficient :
    ∃ q : (V K v).toScheme ⟶ Spec (CommRingCat.of (FractionRing (PowerSeries K))),
      IsPullback q (V K v).ι (a K) (p K v) := by
  let _ : IsLocalization.Away (PowerSeries.X : PowerSeries K) (FractionRing (PowerSeries K)) :=
    EPI.ActualPrincipalGenericFibre.powerSeries_fractionRing_isAway_X K
  exact EPI.ActualPrincipalGenericFibre.basicOpen_isPullback_SpecMap_isAway
    (S := FractionRing (PowerSeries K)) (p K v) PowerSeries.X

def originalCobleDVRFirstGenericCoefficient :
    (V K v).toScheme ⟶ Spec (CommRingCat.of (FractionRing (PowerSeries K))) :=
  Classical.choose (exists_first_generic_coefficient K v)

theorem original_coble_actual_first_generic_fibre_cartesian :
    IsPullback (originalCobleDVRFirstGenericCoefficient K v) (V K v).ι (a K) (p K v) :=
  Classical.choose_spec (exists_first_generic_coefficient K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
