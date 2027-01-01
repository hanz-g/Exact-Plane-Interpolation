import EPIPaperISexticOriginalCobleActualWCanonicalFinitePolynomialUnitComparison
import EPIPaperICobleWBranchSeries

/-! Test the exact same literal canonical polynomial on the actual
extending representative by the already proved finite-cell box.
There is no transported equality of auxiliary polynomials. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev p : Cell.{u} := (ULift.up 1,ULift.up 0)
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW₀ (t : ℕ) := (AW K).obj (A K t)
private abbrev BW₀ (d : ℕ) := (AW K).obj (B K d)

theorem original_Coble_actual_extending_literal_box_of_named
    (d t h : ℕ)
    (eW : nativeLinearHomModuleSheaf (AW₀ K t) (BW₀ K d) ≅
      originalCobleWNamedBidegreeLine K (v K) (z K) h (d/6))
    (m : A K t ⟶ B K d) :
    originalCobleActualWPolynomialReadback K (v K) d t
      (originalCobleWCanonicalActualFramedPolynomialCell K d t p) ((AW K).map m) ∈
        coefficientBox K h (d/6) :=
  original_actual_W_canonical_finite_polynomial_mem_box_of_named K d t h eW ((AW K).map m)

end EPIPaperISexticProj.E0AlgebraicSpecialization
