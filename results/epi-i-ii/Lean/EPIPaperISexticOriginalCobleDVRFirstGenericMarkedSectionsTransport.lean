import EPIPaperISexticOriginalCobleDVRFirstGenericMarkedProductIso
import EPIPaperISexticOriginalCobleDVRFirstGenericActualOpenIso
import EPIPaperISexticOriginalCobleDVRFirstSecondGenericFieldComparison
import EPIActualNativeExplicitScalarTopIso
import BiranIINativeIsoGroundGlobalSections

/-! Same-field transport of actual generic marked product sections to
the literal D(τ) original first-family open. The official native
pullback unit uses the actual already proved scheme iso with both
original coefficient and original first-family arrows. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeExplicitScalarTop EPI.ActualSpecGlobalScalar
open BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev L := FractionRing (PowerSeries K)
private abbrev X := OriginalCobleDVRFirstGenericBlowup K v
private abbrev V := originalCobleDVRFirstGenericOpen K v
private abbrev j := originalCobleDVRFirstGenericBlowupToFirst K v
private abbrev g := originalCobleDVRFirstGenericBlowupToPlane K v
private abbrev cη := Proj.toSpecCoeff (R := L K) (MvPolynomial.homogeneousSubmodule (Fin 3) (L K))
private abbrev q := originalCobleDVRFirstGenericCoefficient K v
private abbrev F (d m : ℕ) := originalCobleDVRFirstMarkedPlaneTwist K v d m
private abbrev M (d m : ℕ) := originalCobleDVRFirstGenericMarkedPlaneTwist K v d m

abbrev originalCobleDVRFirstGenericBlowupFieldScalars : L K →+* Γ(X K v,⊤) :=
  coefficient (g K v ≫ cη K)

theorem original_Coble_actual_first_generic_ground_scalars :
    let _ : (V K v).toScheme.Over (Spec (CommRingCat.of (L K))) := ⟨q K v⟩
    baseRingToGlobalSections (L K) (V K v).toScheme = originalCobleFirstGenericFieldScalars K v :=
  rfl

theorem original_Coble_actual_first_generic_blowup_ground_scalars :
    let _ : (X K v).Over (Spec (CommRingCat.of (L K))) := ⟨g K v ≫ cη K⟩
    baseRingToGlobalSections (L K) (X K v) = originalCobleDVRFirstGenericBlowupFieldScalars K v :=
  rfl

theorem original_coble_actual_generic_marked_sections_transport (d m : ℕ) :
    letI := actualNativeTopModule (originalCobleDVRFirstGenericBlowupFieldScalars K v) (M K v d m)
    letI := actualNativeTopModule (originalCobleFirstGenericFieldScalars K v) ((F K v d m).restrict (V K v).ι)
    Nonempty (Γ(M K v d m,⊤) ≃ₗ[L K] Γ((F K v d m).restrict (V K v).ι,⊤)) := by
  let _ : (X K v).Over (Spec (CommRingCat.of (L K))) := ⟨g K v ≫ cη K⟩
  let _ : (V K v).toScheme.Over (Spec (CommRingCat.of (L K))) := ⟨q K v⟩
  let e := originalCobleDVRFirstGenericActualOpenIso K v
  let _ : e.hom.IsOver (Spec (CommRingCat.of (L K))) :=
    ⟨originalCobleDVRFirstGenericActualOpenIso_over_fraction K v⟩
  obtain ⟨eG,_⟩ := original_coble_actual_first_generic_marked_product_same_insertion K v d m
  let eN : (pullback e.hom).obj (M K v d m) ≅ (F K v d m).restrict (V K v).ι :=
    (pullback e.hom).mapIso eG.symm ≪≫
      (pullbackComp e.hom (j K v)).app (F K v d m) ≪≫
      (pullbackCongr (originalCobleDVRFirstGenericActualOpenIso_over_first K v)).app (F K v d m) ≪≫
        ((restrictFunctorIsoPullback (V K v).ι).app (F K v d m)).symm
  let e₀ := nativeActualIsoPullbackGroundSections (L K) e (M K v d m)
  let e₁ := nativeActualModuleIsoGroundSections (L K) eN
  exact ⟨e₀.trans e₁⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
