import EPIPaperISexticOriginalCobleWActualGammaAFiniteCommonPencil
import EPIPaperISexticOriginalCobleWActualGammaAReciprocalCommonPencil
import EPIPaperISexticOriginalCobleWNativeOffASameAxisConormal
import EPIPaperISexticOriginalCobleDVRSecondEulerActualRefinementCoefficients
import EPIPaperICobleNativeConormalReplacement

/-! Same physical horizontal and vertical Euler choices have identical
native conormal classes on the actual fixed common first affine.
All four genuinely physical ancestry cases are established independently
before assembling the dependent chosen-row atlas. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev T (b : Bool) := OriginalCobleDVRSecondPhysicalAxisChosenData K (v K) b
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q₀ : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q₀
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev O (b : Bool) := originalCobleDVRSecondPhysicalAxisBaseOpen K b
private abbrev k (b : Bool) : Fin 2 := if b then 0 else 1
private theorem axis_le (b : Bool) : O K b≤Proj.basicOpen (grade K) (MvPolynomial.X (k b) : Poly K) :=
  inf_le_left
private theorem axis_le_P (b : Bool) :
    O K b≤Proj.basicOpen (grade K) (originalCobleGammaBranchPolynomialHomogeneous K) :=
  inf_le_right.trans ((le_of_eq (Proj.basicOpen_mul (grade K) (forms K (if b then 1 else 2))
    (originalCobleGammaBranchPolynomialHomogeneous K))).trans inf_le_right)

theorem original_Coble_W_actual_GammaA_finite_same_row_class
    (A : D K) (Q₀ : Q K A) (i : Fin 2) (R₀ R₁ : OriginalCobleWActualGammaARow K A Q₀ i)
    (V : (Y K).affineOpens) (h : V≤U K A) :
    ρ K h R₁.index.val-ρ K h R₀.index.val∈(I K V)^2 :=
  actual_native_conormal_same_class_change_representatives (I K V) _ _
    (originalCobleWActualGammaACommonPencil K A false i V h)
    (originalCobleWActualGammaACommonPencil K A false i V h)
    (original_Coble_W_actual_GammaA_finite_arbitrary_row_same_common_pencil K A Q₀ i R₀ V h)
    (original_Coble_W_actual_GammaA_finite_arbitrary_row_same_common_pencil K A Q₀ i R₁ V h)
    (by rw [sub_self];exact ((I K V)^2).zero_mem)

theorem original_Coble_W_actual_GammaA_reciprocal_same_row_class
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (i : Fin 2) (R₀ R₁ : OriginalCobleWActualGammaAReciprocalRow K A Q₀ P₀ i)
    (V : (Y K).affineOpens) (h : V≤U K A) :
    ρ K h R₁.index.val-ρ K h R₀.index.val∈(I K V)^2 :=
  actual_native_conormal_same_class_change_representatives (I K V) _ _
    (originalCobleWActualGammaACommonPencil K A true i V h)
    (originalCobleWActualGammaACommonPencil K A true i V h)
    (original_Coble_W_actual_GammaA_reciprocal_arbitrary_row_same_common_pencil K A Q₀ P₀ i R₀ V h)
    (original_Coble_W_actual_GammaA_reciprocal_arbitrary_row_same_common_pencil K A Q₀ P₀ i R₁ V h)
    (by rw [sub_self];exact ((I K V)^2).zero_mem)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_mixed_finite_same_row_class
    (A : D K) (Q₀ : Q K A) (Z : T K false) (i : Fin 2)
    (R₀ : OriginalCobleWActualGammaARow K A Q₀ i) (R₁ : OriginalCobleWActualOffARow K false Z i)
    (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤Z.r.U) :
    ρ K h₁ R₁.index.val-ρ K h₀ R₀.index.val∈(I K V)^2 :=
  actual_native_conormal_same_class_change_representatives (I K V) _ _
    (originalCobleWActualGammaACommonPencil K A false i V h₀)
    (originalCobleWActualGammaACommonPencil K A false i V h₀)
    (original_Coble_W_actual_GammaA_finite_arbitrary_row_same_common_pencil K A Q₀ i R₀ V h₀)
    (original_Coble_W_actual_offA_row_same_GammaA_common_pencil K A false Z i R₁ V h₀ h₁
      (original_Coble_DVR_actual_mixed_native_binary_range_of_refinement K A Q₀ false Z V h₀ h₁)
      (original_Coble_DVR_actual_mixed_native_plane_range_of_refinement K A false Z V h₀ h₁))
    (by rw [sub_self];exact ((I K V)^2).zero_mem)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_mixed_reciprocal_same_row_class
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (Z : T K true) (i : Fin 2)
    (R₀ : OriginalCobleWActualGammaAReciprocalRow K A Q₀ P₀ i) (R₁ : OriginalCobleWActualOffARow K true Z i)
    (V : (Y K).affineOpens) (h₀ : V≤U K A) (h₁ : V≤Z.r.U) :
    ρ K h₁ R₁.index.val-ρ K h₀ R₀.index.val∈(I K V)^2 :=
  actual_native_conormal_same_class_change_representatives (I K V) _ _
    (originalCobleWActualGammaACommonPencil K A true i V h₀)
    (originalCobleWActualGammaACommonPencil K A true i V h₀)
    (original_Coble_W_actual_GammaA_reciprocal_arbitrary_row_same_common_pencil K A Q₀ P₀ i R₀ V h₀)
    (original_Coble_W_actual_offA_row_same_GammaA_common_pencil K A true Z i R₁ V h₀ h₁
      (original_Coble_DVR_actual_mixed_native_binary_range_of_refinement K A Q₀ true Z V h₀ h₁)
      (original_Coble_DVR_actual_mixed_native_plane_range_of_refinement K A true Z V h₀ h₁))
    (by rw [sub_self];exact ((I K V)^2).zero_mem)

theorem original_Coble_W_actual_offA_same_row_class
    (b : Bool) (T₀ T₁ : T K b) (i : Fin 2)
    (R₀ : OriginalCobleWActualOffARow K b T₀ i) (R₁ : OriginalCobleWActualOffARow K b T₁ i)
    (V : (Y K).affineOpens) (h₀ : V≤T₀.r.U) (h₁ : V≤T₁.r.U) :
    ρ K h₁ R₁.index.val-ρ K h₀ R₀.index.val∈(I K V)^2 :=
  original_Coble_W_same_offA_axis_actual_native_row_conormal K b i T₀ T₁ R₀ R₁ V h₀ h₁ (O K b)
    (original_Coble_DVR_actual_native_binary_range_monotone K h₀ (O K b) T₀.hV)
    (axis_le K b) (axis_le_P K b)

end EPIPaperISexticProj.E0AlgebraicSpecialization
