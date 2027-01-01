import EPIPaperISexticOriginalCobleWActualGammaAHorizontalPairRefinement
import EPIPaperISexticOriginalCobleWActualGammaAHorizontalArbitraryRows
import EPIPaperISexticOriginalCobleDVRSecondEulerActualRefinementCoefficients
import EPIPaperISexticOriginalCobleWNativeFramedAncestryAgreement

/-! Actual same physical horizontal pair's refined native ring: the
literal original y coordinate and the SAME row conormal square-scale.
No native frame equality or existential cover proof in this module. -/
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
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev I (V : (Y K).affineOpens) := (originalCobleDVRSecondCenter K (v K)).ideal V
private abbrev ρ {U V : (Y K).affineOpens} (h : V≤U) := (originalCobleDVRSecondAffineRestriction K (v K) h).hom
private abbrev L (A : D K) (V : (Y K).affineOpens) (hV : V≤U K A) :=
  originalCobleDVRActualGammaAFrameCommonSection K A V hV
private abbrev f (V : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) V
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)

theorem original_Coble_W_actual_GammaA_horizontal_pair_refinement_base_le
    {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {p_z : W K (v K) ⟶ Proj (grade K)}
    {d : ℕ} {a : Ax.{u}} {x : W K (v K)}
    (S : OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x)
    (T : OriginalCobleWActualGammaAHorizontalPairRefinement K S) :
    T.affine≤U K A :=
  (show T.affine≤S.frame₀.affine from T.le₀).trans S.frame₀.smaller

theorem original_Coble_W_actual_GammaA_horizontal_pair_refined_binary_range
    {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {p_z : W K (v K) ⟶ Proj (grade K)}
    {d : ℕ} {a : Ax.{u}} {x : W K (v K)}
    (S : OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x)
    (T : OriginalCobleWActualGammaAHorizontalPairRefinement K S) :
    ⊤≤(f K T.affine)⁻¹ᵁ Proj.basicOpen (grade K) (formA K) :=
  original_Coble_DVR_actual_native_binary_range_monotone K
    (original_Coble_W_actual_GammaA_horizontal_pair_refinement_base_le K S T)
    (Proj.basicOpen (grade K) (formA K))
    (original_Coble_DVR_GammaA_native_binary_range K A Q₀)

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_GammaA_horizontal_pair_refined_native_coefficients
    {A : D K} {Q₀ : Q K A} {P₀ : P K A Q₀} {p_z : W K (v K) ⟶ Proj (grade K)}
    {d : ℕ} {a : Ax.{u}} {x : W K (v K)}
    (S : OriginalCobleWActualGammaAHorizontalFramedPair K A Q₀ P₀ p_z d a x)
    (T : OriginalCobleWActualGammaAHorizontalPairRefinement K S)
    (B₀ : (Proj (grade K)).Opens) (hB : ⊤≤(f K T.affine)⁻¹ᵁ B₀)
    (hX : B₀≤Xo K 0) (hZ : B₀≤Xo K 1) :
    let hV := original_Coble_W_actual_GammaA_horizontal_pair_refinement_base_le K S T
    let y := L K A T.affine hV A.y
    Ideal.Quotient.mk (I K T.affine) y=
      originalCobleDVRSecondAxisNativePolyRead K (v K) T.affine B₀ hB 1 hZ Polynomial.X ∧
      T.r₁.val-y^2*T.r₀.val∈(I K T.affine)^2 := by
  let V := T.affine
  let h₀ : V≤S.frame₀.affine := T.le₀
  let h₁ : V≤S.frame₁.affine := T.le₁
  let hV := original_Coble_W_actual_GammaA_horizontal_pair_refinement_base_le K S T
  let i₀ := originalCobleWActualGammaAHorizontalFramedPairLeft K S
  let i₁ := originalCobleWActualGammaAHorizontalFramedPairRight K S
  have hR₀ : T.r₀.val=ρ K hV S.row₀.index.val :=
    T.r₀_eq.symm.trans (original_Coble_W_native_framed_ROW_ancestry_restrict K (v K) d
      (originalCobleWActualEulerNativeChosenRow K i₀.1) S.frame₀ V h₀)
  have hR₁ : T.r₁.val=ρ K hV S.row₁.index.val :=
    T.r₁_eq.symm.trans (original_Coble_W_native_framed_ROW_ancestry_restrict K (v K) d
      (originalCobleWActualEulerNativeChosenRow K i₁.1) S.frame₁ V h₁)
  obtain ⟨hy,hRows⟩ := original_Coble_W_actual_GammaA_horizontal_arbitrary_rows_square K A Q₀ P₀ a.down
    S.row₀ S.row₁ V hV _ T.point_mem B₀ hB hX hZ
  let y := L K A V hV A.y
  have hRows' : T.r₁.val-y^2*T.r₀.val∈(I K V)^2 :=
    (congrArg (fun z => z∈(I K V)^2) (congrArg₂ (fun u w => u-y^2*w) hR₁ hR₀)).mpr hRows
  exact ⟨hy,hRows'⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
