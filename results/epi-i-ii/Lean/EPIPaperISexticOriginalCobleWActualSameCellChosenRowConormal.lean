import EPIPaperISexticOriginalCobleWActualSameAxisRowClassCases

/-! Literal exhaustive matching of the two actual row ancestry
constructors in one original Euler cell: incompatible physical
horizontal indices are excluded; matching original rows compare in
the same actual smaller affine quotient I/I². -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q₀ : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q₀
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev C (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (a i : Fin 2) :=
  OriginalCobleWActualEulerNativeRowChoice K A Q₀ P₀ a i
private abbrev R {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {a i : Fin 2} (S : C K A Q₀ P₀ a i) :=
  originalCobleWActualEulerNativeChosenRow K S

private theorem swap {A : Type u} [CommRing A] (I : Ideal A) (x y : A) (h : x-y∈I) : y-x∈I := by
  rw [show y-x=-(x-y) by ring]
  exact I.neg_mem h

private theorem one_ne_zero_fin : (1 : Fin 2) ≠ 0 := by decide
private theorem zero_ne_one_fin : (0 : Fin 2) ≠ 1 := by decide

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_same_cell_chosen_rows_common_conormal
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (a i : Fin 2)
    (S₀ S₁ : C K A Q₀ P₀ a i) (V : (Y K).affineOpens)
    (h₀ : V≤(R K S₀).affine) (h₁ : V≤(R K S₁).affine) :
    ρ K h₁ (R K S₁).index.val-ρ K h₀ (R K S₀).index.val∈(I K V)^2 := by
  cases S₀ with
  | gammaA ha₀ F₀ =>
    cases S₁ with
    | gammaA ha₁ F₁ =>
      exact original_Coble_W_actual_GammaA_finite_same_row_class K A Q₀ i F₀ F₁ V h₀
    | gammaAReciprocal ha₁ F₁ =>
      exact False.elim (one_ne_zero_fin (ha₀.symm.trans ha₁))
    | offA b ha₁ T F₁ =>
      cases b
      · exact original_Coble_W_actual_mixed_finite_same_row_class K A Q₀ T i F₀ F₁ V h₀ h₁
      · exact False.elim (one_ne_zero_fin (ha₀.symm.trans ha₁))
  | gammaAReciprocal ha₀ F₀ =>
    cases S₁ with
    | gammaA ha₁ F₁ =>
      exact False.elim (zero_ne_one_fin (ha₀.symm.trans ha₁))
    | gammaAReciprocal ha₁ F₁ =>
      exact original_Coble_W_actual_GammaA_reciprocal_same_row_class K A Q₀ P₀ i F₀ F₁ V h₀
    | offA b ha₁ T F₁ =>
      cases b
      · exact False.elim (zero_ne_one_fin (ha₀.symm.trans ha₁))
      · exact original_Coble_W_actual_mixed_reciprocal_same_row_class K A Q₀ P₀ T i F₀ F₁ V h₀ h₁
  | offA b ha₀ T₀ F₀ =>
    cases S₁ with
    | gammaA ha₁ F₁ =>
      cases b
      · exact swap _ _ _ (original_Coble_W_actual_mixed_finite_same_row_class K A Q₀ T₀ i F₁ F₀ V h₁ h₀)
      · exact False.elim (zero_ne_one_fin (ha₀.symm.trans ha₁))
    | gammaAReciprocal ha₁ F₁ =>
      cases b
      · exact False.elim (one_ne_zero_fin (ha₀.symm.trans ha₁))
      · exact swap _ _ _ (original_Coble_W_actual_mixed_reciprocal_same_row_class K A Q₀ P₀ T₀ i F₁ F₀ V h₁ h₀)
    | offA b' ha₁ T₁ F₁ =>
      cases b <;> cases b'
      · exact original_Coble_W_actual_offA_same_row_class K false T₀ T₁ i F₀ F₁ V h₀ h₁
      · exact False.elim (one_ne_zero_fin (ha₀.symm.trans ha₁))
      · exact False.elim (zero_ne_one_fin (ha₀.symm.trans ha₁))
      · exact original_Coble_W_actual_offA_same_row_class K true T₀ T₁ i F₀ F₁ V h₀ h₁
end EPIPaperISexticProj.E0AlgebraicSpecialization
