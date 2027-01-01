import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroExactBox
import EPIPaperISexticOriginalCobleDVRSecondActualEulerWExceptionalLineO21

/-! An independent manuscript geometric corollary: actual ambient
exceptional ideal restricted as a module to the original W has six
global sections, via its actual O(2,1), not via the zero image ideal. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeExplicitScalarTop EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev j := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev N := (pullback (j K)).obj (j K).ker.sheaf
private abbrev kW := originalActualGlobalFieldScalar K (originalCobleSecondWToK K (v K))
abbrev originalActualWExceptionalLineHZeroModule : Module K Γ(N K,⊤) :=
  actualNativeTopModule (kW K) (N K)

theorem original_actual_W_exceptional_line_HZero_is_box :
    letI := originalActualWExceptionalLineHZeroModule K
    Nonempty (Γ(N K,⊤) ≃ₗ[K] coefficientBox K 2 1) := by
  let _ := originalActualWExceptionalLineHZeroModule K
  obtain ⟨e⟩ := original_coble_actual_Euler_W_exceptional_ideal_module_is_named_O21 K
  exact ⟨(actualNativeTopIsoLinearEquiv (kW K) e).trans
    (originalActualWNamedHZeroCoefficientBoxIso K 2 1)⟩

theorem original_actual_W_exceptional_line_HZero_finrank_six :
    letI := originalActualWExceptionalLineHZeroModule K
    FiniteDimensional K Γ(N K,⊤) ∧ Module.finrank K Γ(N K,⊤)=6 := by
  let _ := originalActualWExceptionalLineHZeroModule K
  obtain ⟨e⟩ := original_actual_W_exceptional_line_HZero_is_box K
  let f := e.trans (coefficientBoxLinearEquiv K 2 1)
  exact ⟨FiniteDimensional.of_injective f.toLinearMap f.injective,
    e.finrank_eq.trans ((coefficientBox_finrank K 2 1).trans (by decide))⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
