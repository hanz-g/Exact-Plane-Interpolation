import EPIPaperISexticOriginalCobleDVRSecondExtendingHomGenericLinear
import EPIActualPowerDenominatorLocalization

/-! Canonical fraction-field base change for the exact extending native
Hom in the original second degeneration, using the actual generic-open
arrow and its compatible coefficient actions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualPowerDenominatorLocalization
open scoped AlgebraicGeometry TensorProduct

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev R := PowerSeries K
private abbrev L := FractionRing (PowerSeries K)
private abbrev U := originalCobleDVRSecondGenericOpen K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev i := (U K v).ι
private abbrev H (d q t : ℕ) := A K v t ⟶ B K v d q
private abbrev G (d q t : ℕ) := (A K v t).restrict (i K v) ⟶ (B K v d q).restrict (i K v)

/-- No finiteness or rank assumption is needed for this exact isomorphism. -/
def originalCoble_extending_Hom_fractionBaseChange (d q t : ℕ) :
    letI := originalCobleExtendingHomDVRModule K v d q t
    letI := originalCobleExtendingGenericFractionModule K v d q t
    L K ⊗[R K] H K v d q t ≃ₗ[L K] G K v d q t := by
  let _ := originalCobleExtendingHomDVRModule K v d q t
  let _ := originalCobleExtendingGenericFractionModule K v d q t
  let _ := originalCobleExtendingGenericDVRModule K v d q t
  let _ := originalCobleExtendingGenericScalarTower K v d q t
  let _ := EPI.ActualPrincipalGenericFibre.powerSeries_fractionRing_isAway_X K
  exact tensorEquiv_of_injective_of_numerators (PowerSeries.X : R K)
    (originalCoble_extending_Hom_genericRestrictionLinear K v d q t)
    (originalCoble_extending_Hom_genericRestrictionLinear_injective K v d q t)
    (originalCoble_extending_Hom_genericRestrictionLinear_numerators K v d q t)

theorem originalCoble_extending_Hom_fractionBaseChange_tmul (d q t : ℕ)
    (z : L K) (a : H K v d q t) :
    letI := originalCobleExtendingHomDVRModule K v d q t
    letI := originalCobleExtendingGenericFractionModule K v d q t
    originalCoble_extending_Hom_fractionBaseChange K v d q t (z ⊗ₜ[R K] a) =
      z • (restrictFunctor (i K v)).map a := by
  let _ := originalCobleExtendingHomDVRModule K v d q t
  let _ := originalCobleExtendingGenericFractionModule K v d q t
  let _ := originalCobleExtendingGenericDVRModule K v d q t
  let _ := originalCobleExtendingGenericScalarTower K v d q t
  let _ := EPI.ActualPrincipalGenericFibre.powerSeries_fractionRing_isAway_X K
  exact tensorEquiv_of_injective_of_numerators_tmul (PowerSeries.X : R K)
    (originalCoble_extending_Hom_genericRestrictionLinear K v d q t)
    (originalCoble_extending_Hom_genericRestrictionLinear_injective K v d q t)
    (originalCoble_extending_Hom_genericRestrictionLinear_numerators K v d q t) z a

end EPIPaperISexticProj.E0AlgebraicSpecialization
