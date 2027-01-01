import EPIPaperISexticOriginalCobleWActualEulerFramedCellAgreement
import EPIPaperISexticOriginalCobleWNativePhysicalAtlas

/-! Exact chosen original Euler native physical atlas: the only
geometric remaining premises here are the literal global p_z local
factorization equations; actual frames and same-cell agreement are supplied. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q₀ : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q₀
private abbrev J (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (d : ℕ) (p : Cell.{u}) :=
  OriginalCobleWActualEulerFramedIndex K A Q₀ P₀ d p
private abbrev U (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (p_z : W K (v K) ⟶ Proj (grade K)) (d : ℕ) (p : Cell.{u})
    (S : J K A Q₀ P₀ d p) :=
  originalCobleWActualEulerPhysicalFrameData K A Q₀ P₀ p_z d p S

private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev AChart := originalCobleGammaConormalAChart K
private abbrev q := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev j (U : (originalCobleDVRFirstGlued K (v K)).affineOpens) :=
  originalCobleDVRSecondCenterAffineChart K (v K) U
def originalCobleWActualEulerNativePhysicalAtlas
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (p_z : W K (v K) ⟶ Proj (grade K))
    (d : ℕ)
    (hA : pullback.snd (AChart K) (q K)≫p_z=originalCobleDVRActualGammaAFiniteEulerProjection K A Q₀)
    (hAxis : ∀ (b : Bool) (S : T K b),pullback.snd (j K S.r.U) (q K)≫p_z=
      originalCobleDVRSecondPhysicalAxisChosenProjection K (v K) b S) :
    OriginalCobleWNativePhysicalAtlas.{u,u} K (v K) p_z d where
  ι p := J K A Q₀ P₀ d p
  L p S := U K A Q₀ P₀ p_z d p S
  covers p := original_Coble_W_actual_Euler_framed_physical_cell_cover K A Q₀ P₀ p_z d hA hAxis p
  agreement p S₀ S₁ x hx := original_Coble_W_actual_Euler_framed_cell_agreement K A Q₀ P₀ p_z d p S₀ S₁ x hx

end EPIPaperISexticProj.E0AlgebraicSpecialization
