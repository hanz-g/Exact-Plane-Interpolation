import EPIPaperISexticOriginalCobleDVRFirstGenericBlowupCover
import EPIPaperISexticOriginalCobleDVRFirstGenericFibre

/-! The already defined actual principal D(τ) first-family open is
canonically the same marked generic blowup, over both the actual
original first family and the same fraction-field coefficient. This
consumes the actual open coefficient Cartesian theorem; no new
fraction arrow, marking, or family is chosen. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev V := originalCobleDVRFirstGenericOpen K v
private abbrev G := OriginalCobleDVRFirstGenericBlowup K v
private abbrev j := originalCobleDVRFirstGenericBlowupToFirst K v
private abbrev p := originalCobleDVRFirstGenericBlowupToPlane K v
private abbrev q := originalCobleDVRFirstGenericCoefficient K v
private abbrev cη :=
  Proj.toSpecCoeff (R := FractionRing (PowerSeries K))
    (MvPolynomial.homogeneousSubmodule (Fin 3) (FractionRing (PowerSeries K)))

def originalCobleDVRFirstGenericActualOpenIso :
    (V K v).toScheme ≅ G K v :=
  (original_coble_actual_first_generic_fibre_cartesian K v).flip.isoIsPullback _ _
    (originalCobleDVRFirstGenericBlowup_coefficient_cartesian K v)

theorem originalCobleDVRFirstGenericActualOpenIso_over_first :
    (originalCobleDVRFirstGenericActualOpenIso K v).hom≫j K v=(V K v).ι :=
  (original_coble_actual_first_generic_fibre_cartesian K v).flip.isoIsPullback_hom_fst _ _
    (originalCobleDVRFirstGenericBlowup_coefficient_cartesian K v)

theorem originalCobleDVRFirstGenericActualOpenIso_over_fraction :
    (originalCobleDVRFirstGenericActualOpenIso K v).hom≫(p K v≫cη K)=q K v :=
  (original_coble_actual_first_generic_fibre_cartesian K v).flip.isoIsPullback_hom_snd _ _
    (originalCobleDVRFirstGenericBlowup_coefficient_cartesian K v)

theorem originalCobleDVRFirstGenericActualOpenIso_exceptional_ideal :
    (originalCobleDVRFirstGenericExceptionalIdeal K v).comap
      (originalCobleDVRFirstGenericActualOpenIso K v).hom =
      (originalCobleDVRFirstMarkedExceptionalIdeal K v).comap (V K v).ι := by
  let J := originalCobleDVRFirstMarkedExceptionalIdeal K v
  let e := (originalCobleDVRFirstGenericActualOpenIso K v).hom
  calc
    (originalCobleDVRFirstGenericExceptionalIdeal K v).comap e =
        (J.comap (j K v)).comap e :=
      congrArg (fun I => I.comap e) (originalCobleDVRFirstGenericExceptionalIdeal_exact K v).symm
    _ = J.comap (e≫j K v) := (comap_comp J e (j K v)).symm
    _ = J.comap (V K v).ι := congrArg (fun b => J.comap b)
      (originalCobleDVRFirstGenericActualOpenIso_over_first K v)

end EPIPaperISexticProj.E0AlgebraicSpecialization
