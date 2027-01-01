import EPIPaperISexticOriginalCobleWActualEulerPhysicalFrameCover
import EPIPaperISexticOriginalCobleWActualSameCellChosenRowConormal
import EPIPaperISexticOriginalCobleWNativeFramedAncestryAgreement

/-! The actual chosen-arc Euler cell atlas now has its genuine
pointwise native frame overlap agreement, for the same finite Q,
reciprocal P and chosen complementary physical T ancestors. -/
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

private abbrev e (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (p_z : W K (v K) ⟶ Proj (grade K)) (d : ℕ) (p : Cell.{u})
    (S : J K A Q₀ P₀ d p) :=
  originalCobleWNativePhysicalCellFrame K (v K) p_z d p (U K A Q₀ P₀ p_z d p S)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_Euler_framed_cell_agreement
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (p_z : W K (v K) ⟶ Proj (grade K))
    (d : ℕ) (p : Cell.{u}) (S₀ S₁ : J K A Q₀ P₀ d p) (x : W K (v K))
    (hx : x∈(U K A Q₀ P₀ p_z d p S₀).physical⊓(U K A Q₀ P₀ p_z d p S₁).physical) :
    ∃ (V : (W K (v K)).Opens) (h₀ : V≤(U K A Q₀ P₀ p_z d p S₀).physical)
      (h₁ : V≤(U K A Q₀ P₀ p_z d p S₁).physical), x∈V ∧
        restrictNativeFrame (B K (v K) d) (homOfLE h₀) (e K A Q₀ P₀ p_z d p S₀) =
        restrictNativeFrame (B K (v K) d) (homOfLE h₁) (e K A Q₀ P₀ p_z d p S₁) :=
  original_Coble_W_actual_same_cell_frames_agree_from_ancestral_conormal K (v K) p_z d p
    (originalCobleWActualEulerNativeChosenRow K S₀.1) (originalCobleWActualEulerNativeChosenRow K S₁.1)
    S₀.2 S₁.2 x hx
    (original_Coble_W_actual_same_cell_chosen_rows_common_conormal K A Q₀ P₀ p.1.down p.2.down S₀.1 S₁.1)

end EPIPaperISexticProj.E0AlgebraicSpecialization
