import EPIPaperISexticOriginalCobleDVRSecondExtendingHomGeneric
import EPIPaperISexticOriginalCobleDVRSecondGenericFieldScalars

/-! The true restriction of original extending native morphisms to
the actual generic fibre is R-linear, with the actual fraction field
scalar action lying over the original DVR. Its surjectivity after
inverting X is the genuine power-denominator identity. -/
noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeHomScalar
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev R := PowerSeries K
private abbrev L := FractionRing (PowerSeries K)
private abbrev U := originalCobleDVRSecondGenericOpen K v
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev r := originalCobleDVRSecondGlobalParameter K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q
private abbrev f := (U K v).ι
private abbrev H (d q t : ℕ) := A K v t ⟶ B K v d q
private abbrev G (d q t : ℕ) := (A K v t).restrict (f K v) ⟶ (B K v d q).restrict (f K v)
private abbrev c := originalCobleSecondGenericFieldScalars K v
private abbrev cR := (c K v).comp (algebraMap (R K) (L K))

abbrev originalCobleExtendingGenericFractionModule (d q t : ℕ) :
    Module (L K) (G K v d q t) :=
  actualNativeHomModule (c K v) ((A K v t).restrict (f K v)) ((B K v d q).restrict (f K v))

abbrev originalCobleExtendingGenericDVRModule (d q t : ℕ) :
    Module (R K) (G K v d q t) :=
  actualNativeHomModule (cR K v) ((A K v t).restrict (f K v)) ((B K v d q).restrict (f K v))

theorem originalCobleExtendingGenericScalarTower (d q t : ℕ) :
    letI := originalCobleExtendingGenericFractionModule K v d q t
    letI := originalCobleExtendingGenericDVRModule K v d q t
    IsScalarTower (R K) (L K) (G K v d q t) := by
  let _ : Module (L K) (G K v d q t) := originalCobleExtendingGenericFractionModule K v d q t
  let _ : Module (R K) (G K v d q t) := originalCobleExtendingGenericDVRModule K v d q t
  exact IsScalarTower.of_algebraMap_smul (R := R K) (A := L K) (M := G K v d q t) fun _ _ => rfl

def originalCoble_extending_Hom_genericRestrictionLinear (d q t : ℕ) :
    letI := originalCobleExtendingHomDVRModule K v d q t
    letI := originalCobleExtendingGenericDVRModule K v d q t
    H K v d q t →ₗ[R K] G K v d q t :=
  actualNativeHomRestrictLinear (f K v) (M := A K v t) (N := B K v d q)
    (originalCobleSecondDVRScalars K v) (cR K v) (originalCobleSecondGenericFieldScalars_extends_DVR K v)

theorem originalCoble_extending_Hom_genericRestrictionLinear_apply (d q t : ℕ) (a : H K v d q t) :
    originalCoble_extending_Hom_genericRestrictionLinear K v d q t a =
      (restrictFunctor (f K v)).map a := rfl

theorem originalCoble_extending_Hom_genericRestrictionLinear_injective (d q t : ℕ) :
    Function.Injective (originalCoble_extending_Hom_genericRestrictionLinear K v d q t) :=
  originalCoble_extending_Hom_genericRestriction_injective K v d q t

theorem originalCoble_extending_Hom_genericRestrictionLinear_numerators
    (d q t : ℕ) (s : G K v d q t) :
    letI := originalCobleExtendingGenericDVRModule K v d q t
    ∃ (n : ℕ) (a : H K v d q t),
      (PowerSeries.X : R K)^n • s = originalCoble_extending_Hom_genericRestrictionLinear K v d q t a := by
  let _ := originalCobleExtendingGenericDVRModule K v d q t
  obtain ⟨n,a,h⟩ := originalCoble_extending_Hom_genericRestriction_clears_tau K v d q t s
  let z : Γ(X K v,U K v) := (X K v).presheaf.map (U K v).leTop.op (r K v)
  have h₀ : (U K v).topIso.inv z = cR K v (PowerSeries.X : R K) :=
    originalCobleSecondGenericFieldScalars_on_tau K v
  have hPow : (U K v).topIso.inv (z^n) = cR K v ((PowerSeries.X : R K)^n) :=
    (map_pow (U K v).topIso.inv.hom z n).trans
      ((congrArg (fun w : Γ((U K v).toScheme,⊤) => w^n) h₀).trans
        (map_pow (cR K v) (PowerSeries.X : R K) n).symm)
  refine ⟨n,a,?_⟩
  change s ≫ ((B K v d q).restrict (f K v)).globalSectionsSmul
      (cR K v ((PowerSeries.X : R K)^n)) = (restrictFunctor (f K v)).map a
  exact (congrArg (fun b => s ≫ ((B K v d q).restrict (f K v)).globalSectionsSmul b)
    hPow.symm).trans h.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
