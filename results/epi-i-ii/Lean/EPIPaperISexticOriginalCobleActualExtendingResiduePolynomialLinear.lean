import EPIPaperISexticOriginalCobleDVRSecondActualGlobalTargetWeight
import EPIPaperISexticOriginalCobleDVRSecondExtendingHomGenericRank

/-! The actual extending residue quotient maps linearly and injectively
to the canonical finite original W polynomial. This first independent
leaf does not compare the named model, weighted subspace, or generic rank. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWBranchSeries
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev P₀ (d t : ℕ) := originalCobleWCanonicalActualFramedPolynomialCell K d t (⟨1⟩,⟨0⟩)
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev H (d t : ℕ) := A K t ⟶ B K d
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev HW (d t : ℕ) := (AW K).obj (A K t) ⟶ (AW K).obj (B K d)
private abbrev j := (originalCobleDVRSecondGenericOpen K (v K)).ι
private abbrev G (d t : ℕ) := (A K t).restrict (j K) ⟶ (B K d).restrict (j K)


def originalCobleActualExtendingResiduePolynomialLinear (d t : ℕ) :
    letI := originalCobleExtensionHomModule K (v K) d t
    letI := originalCobleExtensionWHomModule K (v K) d t
    let T := originalCobleExtensionHomTauLinear K (v K) d t
    (H K d t ⧸ T.range) →ₗ[K] WChartRing K := by
  let _ := originalCobleExtensionHomModule K (v K) d t
  let _ := originalCobleExtensionWHomModule K (v K) d t
  let T := originalCobleExtensionHomTauLinear K (v K) d t
  let Q := H K d t ⧸ T.range
  let q : Q →ₗ[K] HW K d t := originalCobleExtensionHomWQuotientLinear K (v K) d t
  let R : HW K d t →ₗ[K] WChartRing K := originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t)
  exact R.comp q

theorem original_Coble_actual_extending_residue_polynomial_on_representative
    (d t : ℕ) (m : H K d t) :
    letI := originalCobleExtensionHomModule K (v K) d t
    letI := originalCobleExtensionWHomModule K (v K) d t
    originalCobleActualExtendingResiduePolynomialLinear K d t (Submodule.Quotient.mk m) =
      originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t) ((AW K).map m) := by
  let _ := originalCobleExtensionHomModule K (v K) d t
  let _ := originalCobleExtensionWHomModule K (v K) d t
  let R : HW K d t →ₗ[K] WChartRing K := originalCobleActualWPolynomialReadback K (v K) d t (P₀ K d t)
  change R (originalCobleExtensionHomWQuotientLinear K (v K) d t (Submodule.Quotient.mk m)) = _
  exact congrArg R (originalCobleExtensionHomWQuotientLinear_on_representative K (v K) d t m)

theorem original_Coble_actual_extending_residue_polynomial_injective (d t : ℕ) :
    letI := originalCobleExtensionHomModule K (v K) d t
    letI := originalCobleExtensionWHomModule K (v K) d t
    Function.Injective (originalCobleActualExtendingResiduePolynomialLinear K d t) := by
  let _ := originalCobleExtensionHomModule K (v K) d t
  let _ := originalCobleExtensionWHomModule K (v K) d t
  exact (originalCobleActualWPolynomialReadback_injective K (v K) d t (P₀ K d t)).comp
    (originalCobleExtensionHomWQuotientLinear_injective K (v K) d t)

end EPIPaperISexticProj.E0AlgebraicSpecialization
