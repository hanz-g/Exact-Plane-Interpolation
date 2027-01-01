import EPIPaperISexticOriginalCobleActualExtendingCanonicalFiniteReadbackFunction
import EPIPaperISexticOriginalCobleActualWCanonicalFinitePolynomialUnitComparison
import EPIPaperISexticOriginalCobleDVRSecondActualGlobalTargetWeight

/-! Reuse the two independently strict actual coefficient properties
without re-elaborating a full dependent membership statement.
The inferred proofs are independently audited against the new
exact named finite readback function. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame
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

set_option linter.defProp false in
def original_Coble_actual_named_finite_readback_box
    (d t h : ℕ)
    (eW : nativeLinearHomModuleSheaf (A₀ K t) (B₀ K d) ≅
      originalCobleWNamedBidegreeLine K (v K) (z K) h (d/6))
    (m : A₀ K t ⟶ B₀ K d) :=
  original_actual_W_canonical_finite_polynomial_mem_box_of_named K d t h eW m

set_option linter.defProp false in
def original_Coble_actual_named_extending_readback_weight
    (d t : ℕ) (m : A K t ⟶ B K d) :=
  original_coble_actual_global_target_finite_cell_weight_all_twenty K d t m

end EPIPaperISexticProj.E0AlgebraicSpecialization
