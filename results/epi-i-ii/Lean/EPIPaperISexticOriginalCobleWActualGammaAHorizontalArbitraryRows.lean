import EPIPaperISexticOriginalCobleWGammaAFiniteArbitraryRowConormal
import EPIPaperISexticOriginalCobleWGammaAReciprocalArbitraryRowConormal
import EPIPaperISexticOriginalCobleDVRActualGammaAChosenTargetHorizontalRowsRestriction
import EPIPaperICobleNativeConormalReplacement

/-! The strict actual moving reference horizontal square transition
is unchanged by any native coefficient lifts of the chosen finite
and reciprocal Euler denominator rows. All comparisons occur in
the literal same smaller original first-affine ring. -/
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
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev P (A : D K) (Q₀ : Q K A) := OriginalCobleDVRActualGammaAReciprocalEulerOrderedData K A Q₀
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev L (A : D K) (V : (Y K).affineOpens) (h : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V h
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev X (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_GammaA_horizontal_arbitrary_rows_square
    (A : D K) (Q₀ : Q K A) (P₀ : P K A Q₀) (i : Fin 2)
    (R₀ : OriginalCobleWActualGammaARow K A Q₀ i) (R₁ : OriginalCobleWActualGammaAReciprocalRow K A Q₀ P₀ i)
    (V : (Y K).affineOpens) (hV : V≤U K A) (x : Y K) (hx : x∈V.val)
    (W : (Proj (grade K)).Opens) (hW : ⊤≤(f K V)⁻¹ᵁ W)
    (hX : W≤X K 0) (hZ : W≤X K 1) :
    let y := L K A V hV A.y
    Ideal.Quotient.mk (I K V) y=originalCobleDVRSecondAxisNativePolyRead K (v K) V W hW 1 hZ Polynomial.X ∧
      ρ K hV R₁.index.val-y^2*ρ K hV R₀.index.val∈(I K V)^2 := by
  let y := L K A V hV A.y
  obtain ⟨_,_,hy,_,_,_⟩ := originalCobleDVRActualGammaA_same_frame_common_euler_rows K A V hV W hW hX hZ
  have H := original_Coble_DVR_GammaA_chosen_native_target_horizontal_rows_restricted K A Q₀ P₀
    V hV x hx W hW hX hZ
  have hRef : ρ K hV (originalCobleWGammaAReciprocalReferenceRow K A Q₀ P₀ i).val-
      y^2*ρ K hV (originalCobleWGammaAFiniteReferenceRow K A Q₀ i).val∈(I K V)^2 := by
    by_cases hi : i=0
    · have h : ρ K hV (originalCobleDVRActualGammaAReciprocalCorrectedNativeRow K A Q₀ P₀).val-
          y^2*ρ K hV Q₀.s.val∈(I K V)^2 := H.1
      simpa [originalCobleWGammaAReciprocalReferenceRow,originalCobleWGammaAFiniteReferenceRow,hi] using h
    · have h : ρ K hV P₀.s.val-
          y^2*ρ K hV (originalCobleDVRActualGammaAFiniteCorrectedNativeRow K A Q₀).val∈(I K V)^2 := H.2
      simpa [originalCobleWGammaAReciprocalReferenceRow,originalCobleWGammaAFiniteReferenceRow,hi] using h
  exact ⟨hy,actual_native_conormal_scale_change_representatives (I K V)
    (ρ K hV R₀.index.val) (ρ K hV R₁.index.val)
    (ρ K hV (originalCobleWGammaAFiniteReferenceRow K A Q₀ i).val)
    (ρ K hV (originalCobleWGammaAReciprocalReferenceRow K A Q₀ P₀ i).val) (y^2)
    (original_Coble_W_actual_GammaA_finite_arbitrary_row_conormal_restrict K A Q₀ i R₀ V hV)
    (original_Coble_W_actual_GammaA_reciprocal_arbitrary_row_conormal_restrict K A Q₀ P₀ i R₁ V hV)
    hRef⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
