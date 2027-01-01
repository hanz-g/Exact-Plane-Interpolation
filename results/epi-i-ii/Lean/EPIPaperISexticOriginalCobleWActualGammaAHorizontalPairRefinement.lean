import EPIPaperISexticOriginalCobleWActualGammaAHorizontalFramedPair
import EPIPaperISexticOriginalCobleWPhysicalFramePointRefinement

/-! The exact chosen actual Gamma_A horizontal pair and its SAME
physical point refinement. Split geometric data selection away from
the already native local scalar proof. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII AlgebraicGeometry.Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q₀ : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q₀
private abbrev p₀ (a : Ax.{u}) : Cell.{u} := (ULift.up 1,a)
private abbrev p₁ (a : Ax.{u}) : Cell.{u} := (ULift.up 0,a)

def originalCobleWActualGammaAHorizontalPairLeftPhysical
    {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {p_z : W K (v K) ⟶ Proj (grade K)}
    {d : ℕ} {a : Ax.{u}} {x : W K (v K)}
    (S : OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x) :
    OriginalCobleWNativePhysicalCellFrameData K (v K) p_z d (p₀ a) :=
  originalCobleWActualEulerPhysicalFrameData K A Q₀ P₀ p_z d (p₀ a)
    (originalCobleWActualGammaAHorizontalFramedPairLeft K S)

def originalCobleWActualGammaAHorizontalPairRightPhysical
    {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {p_z : W K (v K) ⟶ Proj (grade K)}
    {d : ℕ} {a : Ax.{u}} {x : W K (v K)}
    (S : OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x) :
    OriginalCobleWNativePhysicalCellFrameData K (v K) p_z d (p₁ a) :=
  originalCobleWActualEulerPhysicalFrameData K A Q₀ P₀ p_z d (p₁ a)
    (originalCobleWActualGammaAHorizontalFramedPairRight K S)

abbrev OriginalCobleWActualGammaAHorizontalPairRefinement
    {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {p_z : W K (v K) ⟶ Proj (grade K)}
    {d : ℕ} {a : Ax.{u}} {x : W K (v K)}
    (S : OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x) :=
  OriginalCobleWPhysicalFramePointRefinement K (v K) p_z d
    (originalCobleWActualGammaAHorizontalPairLeftPhysical K S)
    (originalCobleWActualGammaAHorizontalPairRightPhysical K S) x ⊤

theorem original_Coble_W_actual_GammaA_horizontal_pair_has_native_refinement
    {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {p_z : W K (v K) ⟶ Proj (grade K)}
    {d : ℕ} {a : Ax.{u}} {x : W K (v K)}
    (S : OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x) :
    Nonempty (OriginalCobleWActualGammaAHorizontalPairRefinement K S) :=
  original_Coble_W_native_point_refinement_from_actual_frames K (v K) p_z d
    (originalCobleWActualGammaAHorizontalPairLeftPhysical K S)
    (originalCobleWActualGammaAHorizontalPairRightPhysical K S) x ⟨S.mem₀,S.mem₁⟩ ⊤ trivial

end EPIPaperISexticProj.E0AlgebraicSpecialization
