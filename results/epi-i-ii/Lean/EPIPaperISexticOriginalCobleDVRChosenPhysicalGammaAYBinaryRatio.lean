import EPIPaperISexticOriginalCobleDVRActualGammaAFrameUnitSections
import EPIPaperISexticOriginalCobleDVRSecondGammaACommonAxisCoefficients

/-! The chosen moving first-family coefficient y on the physical
common affine reads as the actual original binary X/Z coordinate.
Both input identities concern the very same chosen witness and r.
No re-computation of the Gamma coefficient or coframe. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIOneMarkedRees HomogeneousLocalization BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K

theorem original_Coble_chosen_physical_GammaA_y_is_actual_binary_XZ
    (A : D K) (V : (Y K).affineOpens)
    (hV : V ≤ originalCobleDVRActualGammaAFrameUnitOpen K A)
    (B : (Proj (grade K)).Opens)
    (hB : ⊤ ≤ (originalCobleDVRSecondAxisNativeToBinary K (v K) V) ⁻¹ᵁ B)
    (hZ : B ≤ Proj.basicOpen (grade K) (MvPolynomial.X (1 : Fin 2))) :
    let s := originalCobleDVRActualGammaAFrameUnitSection K A
    let res := originalCobleDVRSecondAffineRestriction K (v K) hV
    Ideal.Quotient.mk ((originalCobleDVRSecondCenter K (v K)).ideal V) (res (s A.y)) =
      originalCobleDVRSecondAxisNativePolyRead K (v K) V B hB 1 hZ Polynomial.X := by
  obtain ⟨r,hr,_,_,hy,_⟩ := originalCobleDVRActualGammaAFrameUnitSection_common_affine_coefficients K A V hV
  have h := originalCobleDVRSecondGammaACommonFiniteAxisCoefficients K (v K) V r hr B hB hZ
  exact hy.trans h.2.2.symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
