import EPIPaperISexticOriginalCobleActualNamedFiniteReadbackBoxWeightLiteral
import EPIPaperISexticOriginalCobleOldWeightedRangeOfFactorizedReadback
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox EPI.CobleWeightedPolynomialSubspace
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev A₀ (t : ℕ) := (AW K).obj (A K t)
private abbrev B₀ (d : ℕ) := (AW K).obj (B K d)

/-! Compose only the named, independently literal-audited functions.
No old raw native polynomial or dependent affine frame is elaborated
inside this proof. -/

set_option linter.defProp false in
def original_Coble_actual_extending_weighted_readback_range
    (d t h : ℕ)
    (eW : nativeLinearHomModuleSheaf (A₀ K t) (B₀ K d) ≅
      originalCobleWNamedBidegreeLine K (v K) (z K) h (d/6)) :=
  original_Coble_old_weighted_range_of_factorized_readback K h (d/6) t
    (originalCobleActualExtendingCanonicalFiniteReadbackFunction K d t)
    (originalCobleActualExtendingToWRestrictionFunction K d t)
    (originalCobleActualWCanonicalFiniteReadbackFunction K d t) rfl
    (literal_actual_named_finite_readback_box K d t h eW)
    (literal_actual_named_extending_readback_weight K d t)

end EPIPaperISexticProj.E0AlgebraicSpecialization
